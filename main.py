"""Download AMD PDF documents from the documentation hub and the docs.amd.com search API."""  # Describe the module.

from __future__ import annotations  # Allow modern type hints to be evaluated lazily.

import argparse  # Read command line options.
from collections import Counter  # Count the kinds of search results.
import base64  # Decode PDF bytes returned from the browser page.
import hashlib  # Create a stable fallback name from a URL.
import logging  # Write application log messages.
import os  # Remove environment variables that enable Playwright debug output.
import re  # Replace characters that are unsafe in filenames.
import signal  # Catch Ctrl+C.
import sqlite3  # Store the per-run download cache.
import sys  # Send logs to standard output and set the exit code.
import time  # Pause between retries and polling attempts.
import unicodedata  # Convert accented letters to plain letters.
from collections.abc import Iterator  # Type the pagination generator.
from contextlib import closing  # Guarantee that the database connection is closed.
from dataclasses import dataclass  # Create small data containers with little code.
from pathlib import Path  # Work with filesystem paths safely.
from urllib.parse import (
    quote,
    unquote,
    urldefrag,
    urljoin,
    urlsplit,
)  # Parse and normalize URLs.

from playwright.sync_api import (
    BrowserContext,
    Page,
    sync_playwright,
)  # Import the browser automation types.
from playwright.sync_api import (
    Error as PlaywrightError,
)  # Import the base Playwright exception.
from playwright.sync_api import (
    TimeoutError as PlaywrightTimeoutError,
)  # Import the Playwright timeout exception.

START_URL = "https://www.amd.com/en/search/documentation/hub.html#sortCriteria=%40amd_release_date%20descending&numberOfResults=96"  # First results page.
PROJECT_DIRECTORY = (
    Path(__file__).resolve().parent
)  # Keep all output beside this script.
DOWNLOAD_DIRECTORY = (
    PROJECT_DIRECTORY / "PDFs"
)  # Folder that holds the downloaded documents.
DATABASE_PATH = PROJECT_DIRECTORY / "cache.db"  # The single SQLite database file.
RESULT_LINK_SELECTOR = 'a[href]:has(atomic-result-text[field="title"])'  # Matches each search result title link.
NAVIGATION_TIMEOUT_MILLISECONDS = 90_000  # Maximum wait for a page navigation.
RESULTS_TIMEOUT_SECONDS = 60  # Maximum wait for search results to render.
DOWNLOAD_TIMEOUT_MILLISECONDS = (
    15 * 60 * 1_000
)  # Allow 15 minutes for each download attempt.
MAXIMUM_ATTEMPTS = 3  # Number of tries for navigation and downloads.
MAXIMUM_RESTARTS = 10  # Restarts allowed in a row without reaching a new page.

PERMANENT_STATUS_CODES = {
    401,
    403,
    404,
    410,
}  # Refusals that an immediate retry is unlikely to change.
BASE_URL = "https://docs.amd.com/"  # Site that owns the search API.
SEARCH_PATH = "internal/api/webapp/search"  # Search endpoint.
CONTENT_PATH = "api/khub/documents/{}/content"  # Address of a document's file.
PAGE_LIMIT = 20  # API results requested per page.
BLOCKED_EXTENSIONS = (
    "png",
    "jpg",
    "jpeg",
    "gif",
    "webp",
    "avif",
    "svg",
    "ico",
    "woff",
    "woff2",
    "ttf",
    "otf",
    "mp4",
    "webm",
)  # Unneeded files.

BROWSER_FETCH_SCRIPT = """
async ([url, timeoutMilliseconds]) => { // Receive the address and time limit from Python.
    const response = await fetch(url, {signal: AbortSignal.timeout(timeoutMilliseconds)}); // Request the file.
    if (!response.ok) throw new Error(`HTTP status ${response.status}`); // Reject failed responses.
    const blob = await response.blob(); // Read the complete response body.
    return await new Promise((resolve, reject) => { // Wrap the file reader in a promise.
        const reader = new FileReader(); // Create a reader for binary data.
        reader.onload = () => resolve(reader.result.split(",")[1] || ""); // Return only the base64 text.
        reader.onerror = () => reject(reader.error); // Report reading failures.
        reader.readAsDataURL(blob); // Start converting the data to base64.
    }); // Finish the promise.
} // Finish the browser function.
"""  # JavaScript that downloads a file through Chromium's own network stack.

SEARCH_API_SCRIPT = """
async ([url, payload]) => { // Receive the endpoint and body from Python.
    const response = await fetch(url, { // Send the request with the browser's cookies.
        method: "POST", // Use the POST method.
        headers: {"Content-Type": "application/json"}, // Declare a JSON body.
        body: JSON.stringify(payload), // Convert the body to JSON text.
        signal: AbortSignal.timeout(120000) // Stop waiting after two minutes.
    }); // Finish the request.
    if (!response.ok) throw new Error(`HTTP status ${response.status}`); // Reject failed responses.
    const results = (await response.json()).results; // Keep only the results, not the large filter lists.
    return results; // Return them to Python.
} // Finish the browser function.
"""  # JavaScript that calls the search API.

logger = logging.getLogger(
    "amd_pdf_scraper"
)  # Use a named logger so library messages stay hidden.


@dataclass(frozen=True)  # Make document records immutable.
class Document:  # Describe one PDF found in the search results.
    url: str  # Absolute address of the PDF.
    title: str  # Title shown in the search result.
    filename: str  # Name used when saving the file.


@dataclass  # Generate the constructor automatically.
class Statistics:  # Count what happened during the run.
    pages_processed: int = 0  # Number of result pages handled.
    links_discovered: int = 0  # Number of PDF links found.
    downloaded: int = 0  # Number of successful downloads.
    skipped_existing: int = 0  # Number of files already on disk.
    skipped_duplicate: int = 0  # Number of repeated URLs.
    failed: int = 0  # Number of failed downloads.


def configure_logging() -> None:  # Set up console logging for this application only.
    for variable_name in (
        "DEBUG",
        "PWDEBUG",
    ):  # Visit the variables that enable Playwright debugging.
        os.environ.pop(variable_name, None)  # Remove each one if it exists.
    console_handler = logging.StreamHandler(sys.stdout)  # Send messages to the console.
    console_handler.setFormatter(
        logging.Formatter("%(asctime)s | %(levelname)-8s | %(message)s")
    )  # Add time and level.
    logger.addHandler(console_handler)  # Attach the handler to the application logger.
    logger.setLevel(logging.DEBUG)  # Record every level from DEBUG upward.
    logger.propagate = False  # Keep messages out of the root logger.


def initialize_database() -> sqlite3.Connection:  # Create a fresh cache database.
    logger.info(
        "Initializing database at %s", DATABASE_PATH
    )  # Announce database setup.
    for suffix in (
        "",
        "-journal",
        "-wal",
        "-shm",
    ):  # Cover the database and any leftover side files.
        Path(f"{DATABASE_PATH}{suffix}").unlink(
            missing_ok=True
        )  # Delete the old file if present.
    connection = sqlite3.connect(DATABASE_PATH)  # Create and open the new database.
    connection.execute(
        "PRAGMA journal_mode=MEMORY"
    )  # Avoid creating a journal file on disk.
    with connection:  # Commit the schema as one transaction.
        connection.execute(  # Create the cache table.
            "CREATE TABLE downloads ("  # Name the table.
            "url TEXT PRIMARY KEY, "  # Prevent duplicate URL records.
            "filename TEXT NOT NULL, "  # Remember the saved filename.
            "status TEXT NOT NULL CHECK (status IN ('downloaded', 'skipped', 'failed')))"  # Restrict status values.
        )  # Finish the table statement.
        connection.execute(
            "CREATE INDEX filename_index ON downloads (filename)"
        )  # Index filenames for lookups.
    logger.debug("Database table and index created")  # Confirm the schema exists.
    return connection  # Give the open connection to the caller.


def read_status(
    connection: sqlite3.Connection, url: str
) -> str | None:  # Look up a URL in the cache.
    row = connection.execute(
        "SELECT status FROM downloads WHERE url = ?", (url,)
    ).fetchone()  # Query safely.
    logger.debug(
        "Database lookup for %s returned %s", url, row
    )  # Record the lookup result.
    return row[0] if row else None  # Return the status when a record exists.


def record_status(
    connection: sqlite3.Connection, document: Document, status: str
) -> None:  # Save an outcome.
    try:  # Protect the run from database write errors.
        with connection:  # Commit on success and roll back on failure.
            connection.execute(  # Insert a new record or update the existing one.
                "INSERT INTO downloads (url, filename, status) VALUES (?, ?, ?) "  # Add the record.
                "ON CONFLICT(url) DO UPDATE SET status = excluded.status",  # Update only the status on repeats.
                (document.url, document.filename, status),  # Supply the values safely.
            )  # Finish the statement.
    except sqlite3.Error:  # Handle any SQLite failure.
        logger.exception(
            "Database write failed for %s", document.url
        )  # Log the error and continue.
    else:  # Run only when the write succeeded.
        logger.debug(
            "Database stored status %s for %s", status, document.url
        )  # Confirm the write.


def build_filename(
    url: str,
) -> str:  # Derive the same clean filename from a URL on every run.
    original_name = unquote(
        urlsplit(url).path.rsplit("/", 1)[-1]
    )  # Take the decoded last path segment.
    stem = re.sub(
        r"(\.pdf)+$", "", original_name, flags=re.IGNORECASE
    )  # Remove any .pdf so it is added only once.
    plain_text = (
        unicodedata.normalize("NFKD", stem).encode("ascii", "ignore").decode()
    )  # Turn accented letters plain.
    clean_stem = re.sub(r"[^a-z0-9]+", "_", plain_text.lower()).strip(
        "_"
    )  # Turn each run of other characters into one _.
    clean_stem = clean_stem[:200].rstrip("_")  # Keep the name within filesystem limits.
    if not clean_stem:  # Handle names that contain no usable characters.
        clean_stem = hashlib.sha256(url.encode()).hexdigest()[
            :16
        ]  # Use a stable code made from the URL.
    return f"{clean_stem}.pdf"  # Add the lowercase extension.


def normalize_pdf_url(
    page_url: str, href: str
) -> str | None:  # Validate and normalize a link.
    try:  # Guard against malformed addresses.
        absolute_url = urldefrag(
            urljoin(page_url, href.strip())
        ).url  # Resolve relative links and drop fragments.
        parts = urlsplit(absolute_url)  # Split the address into components.
    except ValueError:  # Handle addresses that cannot be parsed.
        logger.warning("Ignoring invalid URL: %r", href)  # Report the bad link.
        return None  # Signal that the link is unusable.
    is_web_address = parts.scheme in {"http", "https"} and bool(
        parts.netloc
    )  # Require a real web address.
    return (
        absolute_url if is_web_address and parts.path.lower().endswith(".pdf") else None
    )  # Accept only PDFs.


def read_result_links(
    page: Page,
) -> list[dict[str, str]]:  # Read every result link currently displayed.
    return page.locator(
        RESULT_LINK_SELECTOR
    ).evaluate_all(  # Run JavaScript across all matching links.
        """anchors => anchors.map(anchor => ({ // Build one object per link.
            href: anchor.getAttribute("href") || "", // Read the link address.
            title: (anchor.querySelector("atomic-text[value]")?.getAttribute("value") // Prefer the title attribute.
                || anchor.innerText || anchor.textContent || "").trim() // Otherwise use the visible text.
        }))"""  # Return the collected objects.
    )  # Finish the evaluation.


def wait_for_results(
    page: Page, previous_addresses: tuple[str, ...] = ()
) -> list[dict[str, str]]:  # Await new results.
    deadline = time.monotonic() + RESULTS_TIMEOUT_SECONDS  # Calculate when to give up.
    last_addresses: tuple[str, ...] = ()  # Remember the previous reading.
    while time.monotonic() < deadline:  # Keep polling until the time limit.
        page.wait_for_timeout(1_500)  # Give JavaScript time to render.
        links = read_result_links(page)  # Read the current links.
        addresses = tuple(
            link["href"] for link in links
        )  # Summarize the page by its addresses.
        if (
            addresses
            and addresses != previous_addresses
            and addresses == last_addresses
        ):  # Require new, stable results.
            return links  # Return the finished result list.
        last_addresses = addresses  # Save this reading for comparison.
    raise PlaywrightTimeoutError(
        "Search results did not load or did not change in time"
    )  # Report the timeout.


def dismiss_cookie_banner(
    page: Page,
) -> None:  # Close the consent banner that can block clicks.
    accept_button = page.locator(
        "#onetrust-accept-btn-handler"
    )  # Locate the usual accept button.
    try:  # The banner is optional.
        if accept_button.is_visible():  # Check whether it is on screen.
            accept_button.click(timeout=5_000)  # Close the banner.
            logger.debug("Cookie banner dismissed")  # Record the action.
    except PlaywrightError as error:  # Ignore banner problems.
        logger.debug("Cookie banner could not be dismissed: %s", error)  # Record why.


def open_start_page(
    page: Page,
) -> list[dict[str, str]]:  # Load the first results page with retries.
    for attempt in range(1, MAXIMUM_ATTEMPTS + 1):  # Try a limited number of times.
        try:  # Catch navigation and rendering problems.
            logger.info(
                "Navigating to %s (attempt %d)", START_URL, attempt
            )  # Announce navigation.
            page.goto("about:blank")  # Reset so a retry performs a full load.
            response = page.goto(
                START_URL, wait_until="domcontentloaded"
            )  # Open the search page.
            if response and not response.ok:  # Detect an error or blocked response.
                raise PlaywrightError(
                    f"HTTP status {response.status}"
                )  # Treat it as a failure.
            links = wait_for_results(page)  # Wait for the rendered results.
        except PlaywrightError as error:  # Handle the failure.
            check_browser(error)  # A closed browser needs a restart, not a reload.
            logger.warning("Page load failed: %s", error)  # Report the problem.
            time.sleep(attempt * 5)  # Back off before retrying.
        else:  # Run when loading worked.
            logger.info("Page loaded")  # Confirm success.
            return links  # Hand back the first results.
    raise RuntimeError(
        "The documentation page could not be loaded"
    )  # Stop after all attempts fail.


def iterate_result_pages(
    page: Page,
) -> Iterator[list[dict[str, str]]]:  # Produce each page of results in turn.
    links = open_start_page(page)  # Load the first page.
    seen_pages: set[tuple[str, ...]] = set()  # Track page contents to prevent loops.
    page_number = 1  # Count pages for logging.
    while True:  # Continue until pagination ends.
        addresses = tuple(
            link["href"] for link in links
        )  # Identify this page by its links.
        if addresses in seen_pages:  # Detect a repeated page.
            logger.error(
                "Page %d repeats an earlier page; stopping pagination", page_number
            )  # Report the loop.
            break  # Leave the pagination loop.
        seen_pages.add(addresses)  # Remember this page.
        current_button = page.locator(
            'nav[aria-label="Pagination"] [aria-current="page"]'
        )  # Find the active page.
        shown_number = (
            current_button.first.text_content()
            if current_button.count()
            else str(page_number)
        )  # Read it.
        logger.info(
            "Processing results page %s", (shown_number or "").strip() or page_number
        )  # Log the number.
        yield links  # Pause while the caller downloads this page.
        dismiss_cookie_banner(page)  # Clear anything covering the pager.
        next_button = page.get_by_role("navigation", name="Pagination").get_by_role(
            "button", name="Next", exact=True
        )  # Find Next.
        try:  # Catch pagination problems.
            next_button.wait_for(
                state="visible", timeout=15_000
            )  # Wait for the button to appear.
            if not next_button.is_enabled():  # Check whether this is the last page.
                logger.info(
                    "Next button is disabled; reached the last page"
                )  # Explain why we stop.
                break  # Finish pagination.
            for attempt in range(
                1, MAXIMUM_ATTEMPTS + 1
            ):  # Retry a page change that does not happen.
                logger.info(
                    "Moving to the next page (attempt %d)", attempt
                )  # Announce navigation.
                next_button.click()  # Request the next page.
                try:  # Watch for new results.
                    links = wait_for_results(
                        page, addresses
                    )  # Wait until the links change.
                except (
                    PlaywrightTimeoutError
                ):  # The results stayed the same or never appeared.
                    logger.warning("New results did not appear")  # Report the delay.
                    if tuple(link["href"] for link in read_result_links(page)) not in (
                        (),
                        addresses,
                    ):  # Page moved late.
                        links = wait_for_results(
                            page, addresses
                        )  # Wait once more without clicking again.
                        break  # Accept the new page.
                else:  # The new page loaded.
                    break  # Stop retrying.
            else:  # Run when every attempt failed.
                raise PlaywrightError(
                    "The next results page did not load"
                )  # Restart the browser.
        except PlaywrightError as error:  # Handle a missing or broken pager.
            check_browser(error)  # Report a closed browser clearly.
            raise  # Let the job restart.
        page_number += 1  # Advance the page counter.


def block_unneeded_resources(
    context: BrowserContext, page: Page
) -> None:  # Stop images, fonts and videos loading.
    session = context.new_cdp_session(
        page
    )  # Connect to the tab without disabling the browser cache.
    session.send("Network.enable")  # Turn on network controls.
    patterns = [
        pattern
        for name in BLOCKED_EXTENSIONS
        for pattern in (f"*.{name}", f"*.{name}?*")
    ]  # Build the patterns.
    session.send(
        "Network.setBlockedURLs", {"urls": patterns}
    )  # Block matching requests before they are sent.
    logger.debug(
        "Blocking images, fonts and videos on the results page"
    )  # Record the setting.


def stop_on_interrupt(statistics: Statistics) -> None:  # Make Ctrl+C end the program.
    def handle_interrupt(signal_number, frame) -> None:  # Run when Ctrl+C is pressed.
        try:  # Printing must never prevent the exit.
            logger.warning(
                "Interrupted by the user; closing the browser and exiting"
            )  # Explain.
            log_summary(statistics)  # Show the totals so far.
            sys.stdout.flush()  # Write out the messages.
        finally:  # Always exit.
            os._exit(
                130
            )  # Ending Python disconnects Playwright, which closes Chromium.

    signal.signal(
        signal.SIGINT, handle_interrupt
    )  # Replace the default Ctrl+C behaviour.


def close_browser(browser) -> None:  # Close Chromium without hiding an earlier error.
    try:  # The browser may already be gone.
        browser.close()  # Close it.
    except Exception as error:  # Ignore failures while closing.
        logger.debug(
            "Browser was already closed: %s", str(error).split("\\n")[0]
        )  # Record why.
    else:  # Closing worked.
        logger.info("Browser closed")  # Confirm cleanup.


class BrowserLost(Exception):  # Signal that Chromium closed or crashed.
    """The browser can no longer be used."""  # Describe the error.


def check_browser(
    error: Exception,
) -> None:  # Turn a closed-browser error into BrowserLost.
    message = str(error)  # Read the error text.
    if any(
        text in message for text in ("has been closed", "Target closed", "crashed")
    ):  # Recognize a lost browser.
        raise BrowserLost(
            message.split("\n")[0]
        ) from error  # Stop the current work so it can restart.


def is_permanent_failure(
    error: Exception,
) -> bool:  # Decide whether asking again would waste bandwidth.
    if isinstance(error, ValueError):  # The server sent something that is not a PDF.
        return True  # Do not download it again.
    match = re.search(
        r"HTTP status (\d{3})", str(error)
    )  # Find the status code in the message.
    return (
        bool(match) and int(match.group(1)) in PERMANENT_STATUS_CODES
    )  # Check for a lasting refusal.


def download_through_tab(
    context: BrowserContext, url: str
) -> bytes:  # Download by opening the file in a real tab.
    tab = context.new_page()  # Open a separate tab so the results page is untouched.
    try:  # Guarantee that the tab is closed.
        downloads = []  # Collect the download started by the tab.
        error_statuses: list[int] = []  # Collect failed HTTP status codes.
        session = context.new_cdp_session(
            tab
        )  # Connect to Chromium's developer protocol.

        def force_download(
            event: dict,
        ) -> None:  # Inspect each page response before Chromium displays it.
            status = event.get("responseStatusCode")  # Read the HTTP status.
            request = {"requestId": event["requestId"]}  # Identify the paused request.
            if status == 200:  # Change only successful responses.
                headers = [
                    header
                    for header in event.get(
                        "responseHeaders", []
                    )  # Copy the existing headers.
                    if header["name"].lower() != "content-disposition"
                ]  # Drop the old display instruction.
                headers.append(
                    {"name": "Content-Disposition", "value": "attachment"}
                )  # Ask Chromium to save the file.
                session.send(
                    "Fetch.continueResponse",
                    {**request, "responseCode": status, "responseHeaders": headers},
                )  # Resume.
            else:  # Leave redirects and errors unchanged.
                if status and status >= 400:  # Detect a failed response.
                    error_statuses.append(status)  # Remember the status.
                session.send(
                    "Fetch.continueRequest", request
                )  # Resume without changes.

        session.on(
            "Fetch.requestPaused", force_download
        )  # Register the response handler.
        finished_states: list[str] = []  # Collect the final state of the download.
        session.on(
            "Page.downloadProgress",
            lambda event: event["state"] != "inProgress"
            and finished_states.append(event["state"]),
        )  # Watch progress.
        session.send("Page.enable")  # Turn on download progress events.
        session.send(
            "Fetch.enable",
            {"patterns": [{"resourceType": "Document", "requestStage": "Response"}]},
        )  # Watch pages.
        tab.on(
            "download", lambda download: downloads.append(download)
        )  # Capture the download when it starts.
        deadline = (
            time.monotonic() + DOWNLOAD_TIMEOUT_MILLISECONDS / 1_000
        )  # Set the time limit for this attempt.
        try:  # Navigation raises an error when it turns into a download.
            tab.goto(
                url,
                referer=START_URL,
                wait_until="commit",
                timeout=DOWNLOAD_TIMEOUT_MILLISECONDS,
            )  # Open the file address.
        except PlaywrightError as error:  # Inspect the navigation error.
            if "Download is starting" not in str(
                error
            ):  # Separate real failures from downloads.
                raise  # Pass real failures to the caller.
        while not (
            downloads and finished_states
        ):  # Wait for the download to start and finish.
            if error_statuses:  # The server refused the request.
                raise PlaywrightError(
                    f"HTTP status {error_statuses[-1]}"
                )  # Report the refusal.
            if time.monotonic() > deadline:  # Give up after 15 minutes.
                raise PlaywrightError("The download timed out")  # Report the problem.
            tab.wait_for_timeout(250)  # Let browser events arrive.
        if failure := downloads[
            0
        ].failure():  # Wait for completion and check for an error.
            raise PlaywrightError(f"Download failed: {failure}")  # Report the failure.
        content = Path(downloads[0].path()).read_bytes()  # Read the completed download.
        downloads[0].delete()  # Remove the browser's temporary copy.
        return content  # Return the file contents.
    finally:  # Run on success and failure.
        tab.close()  # Close the download tab.


def fetch_pdf_bytes(
    page: Page, context: BrowserContext, url: str
) -> bytes:  # Retrieve one file.
    same_site = urlsplit(url).netloc == urlsplit(page.url).netloc  # Compare the hosts.
    if (
        same_site and "/api/khub/" not in url
    ):  # API files can be huge, so they skip page memory.
        try:  # This is the fastest method.
            encoded = page.evaluate(
                BROWSER_FETCH_SCRIPT, [url, DOWNLOAD_TIMEOUT_MILLISECONDS]
            )  # Fetch inside Chromium.
            return base64.b64decode(encoded)  # Convert the text back to bytes.
        except (
            PlaywrightError
        ) as error:  # Redirects or network errors can stop the fetch.
            if is_permanent_failure(
                error
            ):  # The server has already given a clear answer.
                raise  # Do not send a second request.
            logger.debug(
                "In-page fetch failed, using a tab: %s", str(error).splitlines()[0]
            )  # Explain the fallback.
    return download_through_tab(
        context, url
    )  # Other sites need a real browser navigation.


def save_pdf(
    page: Page, context: BrowserContext, document: Document
) -> bool:  # Download and save with retries.
    destination = DOWNLOAD_DIRECTORY / document.filename  # Final location of the file.
    partial_path = (
        DOWNLOAD_DIRECTORY / f"{document.filename}.part"
    )  # Temporary location while writing.
    for attempt in range(1, MAXIMUM_ATTEMPTS + 1):  # Try a limited number of times.
        logger.info(
            "Downloading %s (attempt %d)", document.url, attempt
        )  # Announce the attempt.
        try:  # Catch request and disk problems.
            content = fetch_pdf_bytes(page, context, document.url)  # Retrieve the file.
            if b"%PDF-" not in content[:1024]:  # Reject error pages disguised as PDFs.
                raise ValueError(
                    "Response is not a PDF document"
                )  # Report the bad content.
            partial_path.write_bytes(content)  # Write to the temporary file first.
            partial_path.replace(
                destination
            )  # Rename only after the write is complete.
        except (
            PlaywrightError,
            OSError,
            ValueError,
        ) as error:  # Handle expected failures.
            check_browser(error)  # A lost browser is not the fault of this file.
            logger.warning(
                "Download attempt failed for %s: %s",
                document.url,
                str(error).split("\n")[0],
            )  # Report the reason.
            if is_permanent_failure(
                error
            ):  # Another request would get the same answer.
                break  # Stop retrying to save bandwidth.
            if attempt < MAXIMUM_ATTEMPTS:  # Pause only if another attempt remains.
                time.sleep(attempt * 2)  # Wait longer after each failure.
        else:  # Run when the file was saved.
            logger.info(
                "Downloaded %s (%d bytes)", destination.name, len(content)
            )  # Confirm success.
            return True  # Report success.
        finally:  # Always clean up, including after Ctrl+C.
            partial_path.unlink(missing_ok=True)  # Remove any leftover temporary file.
    return False  # Report that every attempt failed.


def process_document(
    page: Page,
    context: BrowserContext,
    connection: sqlite3.Connection,  # Accept shared resources.
    document: Document,
    statistics: Statistics,
) -> None:  # Accept the document and counters.
    logger.debug(
        "Title: %s | URL: %s | Filename: %s",
        document.title,
        document.url,
        document.filename,
    )  # Show details.
    status = read_status(connection, document.url)  # Check the cache.
    match status:  # Choose an action from the cached status.
        case "downloaded" | "skipped":  # The URL was already handled successfully.
            statistics.skipped_duplicate += 1  # Count the duplicate.
            logger.info("Skipping duplicate URL: %s", document.url)  # Report it.
            return  # Do nothing more.
        case "failed":  # An earlier attempt did not work.
            logger.info(
                "Retrying previously failed URL: %s", document.url
            )  # Allow another try.
    if (
        DOWNLOAD_DIRECTORY / document.filename
    ).exists():  # Never overwrite an existing file.
        statistics.skipped_existing += 1  # Count the skip.
        logger.info("Skipping existing file: %s", document.filename)  # Report it.
        record_status(connection, document, "skipped")  # Remember the outcome.
    elif save_pdf(page, context, document):  # Download the missing file.
        statistics.downloaded += 1  # Count the success.
        if status == "failed":  # This URL was previously counted as a failure.
            statistics.failed -= 1  # Correct the failure total.
        record_status(connection, document, "downloaded")  # Remember the success.
    else:  # The download did not succeed.
        statistics.failed += status != "failed"  # Count each failed URL only once.
        logger.error("Failed download: %s", document.url)  # Report the failure.
        record_status(
            connection, document, "failed"
        )  # Remember it so it can be retried.


def scrape(
    connection: sqlite3.Connection, statistics: Statistics, progress: dict
) -> None:  # Run the browser session.
    with sync_playwright() as playwright:  # Start and later stop Playwright.
        logger.info("Launching Chromium")  # Announce browser startup.
        browser = playwright.chromium.launch(
            headless=False, handle_sigint=False
        )  # Use a visible window, which sites block less often.
        try:  # Ensure the browser is closed.
            context = browser.new_context(
                locale="en-US", viewport={"width": 1366, "height": 900}
            )  # Create a session.
            context.set_default_navigation_timeout(
                NAVIGATION_TIMEOUT_MILLISECONDS
            )  # Limit navigation waits.
            results_page = context.new_page()  # Open the tab used for searching.
            block_unneeded_resources(
                context, results_page
            )  # Save bandwidth on every results page.
            for page_number, links in enumerate(
                iterate_result_pages(results_page), 1
            ):  # Visit every page.
                if (
                    page_number < progress["hub_page"]
                ):  # This page was finished before the restart.
                    continue  # Move on without downloading.
                documents = []  # Collect the PDFs on this page.
                for link in links:  # Examine each result link.
                    if url := normalize_pdf_url(
                        results_page.url, link["href"]
                    ):  # Keep valid PDF addresses.
                        documents.append(
                            Document(url, link["title"], build_filename(url))
                        )  # Store the document.
                logger.info(
                    "Found %d PDF links on this page", len(documents)
                )  # Report the count.
                statistics.links_discovered += len(documents)  # Add to the total.
                for document in documents:  # Download one at a time.
                    try:  # Isolate each document's errors.
                        process_document(
                            results_page, context, connection, document, statistics
                        )  # Handle it.
                    except BrowserLost:  # The browser is gone.
                        raise  # Let the job restart.
                    except Exception:  # Catch anything unexpected.
                        statistics.failed += 1  # Count the failure.
                        logger.exception(
                            "Unexpected error for %s", document.url
                        )  # Log it and continue.
                statistics.pages_processed += 1  # Count the finished page.
                progress["hub_page"] = page_number + 1  # Resume after this page.
        finally:  # Run on success, failure, or interruption.
            close_browser(browser)  # Close Chromium.


def search_api(page, page_number):  # Request one page of results with retries.
    payload = {  # Build the request body.
        "query": "",
        "metadataFilters": [],
        "priors": [],  # Match everything without filters.
        "page": page_number,
        "limit": PAGE_LIMIT,  # Choose the page and its size.
        "sortId": "relevance",
        "contentLocale": "en-US",  # Sort order and language.
        "virtualField": "EVERYWHERE",
        "keywordMatch": None,  # Search all fields.
        "taruqaTemplateOverride": None,
        "stickyFiltersId": None,  # Use the defaults.
    }  # Finish the body.
    for attempt in range(1, MAXIMUM_ATTEMPTS + 1):  # Try a limited number of times.
        try:  # Catch request failures.
            return page.evaluate(
                SEARCH_API_SCRIPT, [urljoin(BASE_URL, SEARCH_PATH), payload]
            )  # Call the API.
        except PlaywrightError as error:  # Handle the failure.
            check_browser(error)  # Restart instead of retrying a closed browser.
            logger.warning(
                "Search page %d failed: %s", page_number, str(error).split("\n")[0]
            )  # Report it.
            if is_permanent_failure(error):  # Repeating will not help.
                break  # Stop retrying.
            if attempt < MAXIMUM_ATTEMPTS:  # Another try remains.
                time.sleep(attempt * 10)  # Back off before retrying.
    return None  # Report that the page could not be read.


def extract_documents(results):  # Pick the PDF documents out of one result page.
    for result in results["retrievedResults"]:  # Visit every result.
        for variant in result["variants"]:  # A result can hold several versions.
            details = variant.get("ud")  # Only file documents have this section.
            if (
                not details or details.get("mimeType") != "application/pdf"
            ):  # Skip web articles and other files.
                continue  # No request is made for them.
            metadata = {
                item["key"]: item["values"] for item in details.get("allMetadata", [])
            }  # Index the metadata.
            name = (metadata.get("ft:filename") or [details["id"]])[
                0
            ]  # Prefer the original filename.
            url = urljoin(
                BASE_URL, CONTENT_PATH.format(quote(details["id"], safe="~"))
            )  # Build the file address.
            yield Document(
                url, details.get("title", name), build_filename(quote(name))
            )  # Emit it.


def describe_kinds(results):  # Count what kind of items one result page holds.
    return Counter(  # Tally every version of every result.
        variant.get("ud", {}).get("mimeType")
        or variant.get("type", "unknown")  # File type, or web document type.
        for result in results  # Visit each result.
        for variant in result["variants"]  # Visit each version.
    )  # Finish the tally.


def save_shared_names(
    page, context, connection, statistics, names
):  # Save documents whose filenames clash.
    shared = [
        group for group in names.values() if len(group) > 1
    ]  # Keep names used by several documents.
    total = sum(len(group) for group in shared)  # Count the documents involved.
    logger.info(
        "Saving %d documents that share a filename, each with its own code", total
    )  # Explain.
    for group in shared:  # Visit each shared name.
        for url, document in group.items():  # Visit each document using it.
            code = hashlib.sha256(url.encode()).hexdigest()[
                :8
            ]  # Make a code that is the same on every run.
            filename = f"{document.filename.removesuffix('.pdf')}_{code}.pdf"  # Add the code to the name.
            unique = Document(
                url, document.title, filename
            )  # Describe the file under its new name.
            if (
                DOWNLOAD_DIRECTORY / filename
            ).exists():  # It was saved by an earlier run.
                statistics.skipped_existing += 1  # Count the skip.
            elif save_pdf(page, context, unique):  # Download it.
                statistics.downloaded += 1  # Count the success.
                record_status(connection, unique, "downloaded")  # Remember the success.
            else:  # The download did not succeed.
                statistics.failed += 1  # Count the failure.
                record_status(connection, unique, "failed")  # Remember the failure.


def crawl_search_results(
    page, context, connection, statistics, progress
):  # Walk through the result pages.
    page_number = progress["page"]  # Start where the last browser stopped.
    names = progress.setdefault(
        "names", {}
    )  # Remember which address first used each filename.
    while True:  # Continue until the server has no more results.
        results = search_api(page, page_number)  # Request this page.
        if results is None:  # The request failed.
            logger.error("Stopped at API search page %d", page_number)  # Explain.
            return False  # Report an incomplete run.
        found = results.get("retrievedResults", [])  # Read the result list.
        if not found:  # An empty page means the end.
            reason = "the server returned an empty page"  # Explain the stop.
            break  # Finish.
        documents = list(extract_documents(results))  # Find the PDFs.
        logger.info(  # Report what the page contained.
            "Page %d: %d results, %d PDFs, contents %s",  # Message layout.
            page_number,
            len(found),
            len(documents),
            dict(describe_kinds(found)),  # Values.
        )  # Finish the message.
        statistics.links_discovered += len(documents)  # Count them.
        for document in documents:  # Download one at a time.
            names.setdefault(document.filename, {})[
                document.url
            ] = document  # Group documents by filename.
            try:  # Keep one failure from ending the run.
                process_document(
                    page, context, connection, document, statistics
                )  # Check and download.
            except BrowserLost:  # The browser is gone.
                raise  # Let the job restart.
            except Exception:  # Catch anything unexpected.
                statistics.failed += 1  # Count it.
                logger.exception("Unexpected error for %s", document.url)  # Log it.
        statistics.pages_processed += 1  # Count the page.
        if not results.get("moreResults"):  # The server says this was the last page.
            reason = "the server reported no more results"  # Explain the stop.
            break  # Finish.
        page_number += 1  # Move to the next page.
        progress["page"] = page_number  # Remember it in case the browser closes.
    logger.info(
        "API search ended at page %d because %s", page_number, reason
    )  # Say why it ended.
    save_shared_names(
        page, context, connection, statistics, names
    )  # Save every document in each clash.
    return True  # Report completion.


def scrape_docs_amd(
    connection: sqlite3.Connection, statistics: Statistics, progress: dict
) -> None:  # Download everything found by the docs.amd.com search API.
    with sync_playwright() as playwright:  # Start and later stop Playwright.
        logger.info("Launching Chromium")  # Announce browser startup.
        browser = playwright.chromium.launch(
            headless=False, handle_sigint=False
        )  # Open a visible window.
        try:  # Ensure the browser closes.
            context = browser.new_context()  # Create a session.
            page = context.new_page()  # Open a tab.
            block_unneeded_resources(context, page)  # Save bandwidth.
            page.goto(
                BASE_URL, wait_until="load", timeout=NAVIGATION_TIMEOUT_MILLISECONDS
            )  # Get fresh cookies.
            if not crawl_search_results(
                page, context, connection, statistics, progress
            ):  # Walk every page.
                raise RuntimeError(
                    "The API search did not finish"
                )  # Report an incomplete run.
        finally:  # Run on success, failure, or interruption.
            close_browser(browser)  # Close Chromium.


def log_summary(statistics: Statistics) -> None:  # Display the final totals.
    logger.info("========== Final summary ==========")  # Print a heading.
    logger.info(
        "Pages processed:            %d", statistics.pages_processed
    )  # Show pages.
    logger.info(
        "PDF links discovered:       %d", statistics.links_discovered
    )  # Show links.
    logger.info(
        "Successfully downloaded:    %d", statistics.downloaded
    )  # Show downloads.
    logger.info(
        "Skipped (already existed):  %d", statistics.skipped_existing
    )  # Show existing files.
    logger.info(
        "Duplicate URLs skipped:     %d", statistics.skipped_duplicate
    )  # Show duplicates.
    logger.info("Failed downloads:           %d", statistics.failed)  # Show failures.
    logger.info(
        "Download directory:         %s", DOWNLOAD_DIRECTORY
    )  # Show the folder.


def parse_arguments() -> argparse.Namespace:  # Read the command line.
    parser = argparse.ArgumentParser(
        description=__doc__, add_help=False
    )  # Create the option reader.
    parser.add_argument(  # Choose which source to download from.
        "source",
        nargs="?",
        choices=("documentation-hub", "docs-amd"),
        help="omit to run both",
    )  # Finish the source option.
    return parser.parse_args()  # Return the chosen options.


def main() -> int:  # Coordinate the whole program.
    options = (
        parse_arguments()
    )  # Stop early on a wrong argument, before touching any files.
    configure_logging()  # Set up logging.
    statistics = Statistics()  # Start all counters at zero.
    stop_on_interrupt(statistics)  # Make Ctrl+C close everything.
    exit_code = 0  # Assume success.
    progress = {"page": 1, "hub_page": 1}  # Remember where each job is across restarts.
    tasks = {  # Connect each argument to its job.
        "documentation-hub": lambda connection: scrape(
            connection, statistics, progress
        ),  # Search results on amd.com.
        "docs-amd": lambda connection: scrape_docs_amd(
            connection, statistics, progress
        ),  # API search.
    }  # Finish the job list.
    selected = (
        [options.source] if options.source else list(tasks)
    )  # Run one job, or both in order.
    try:  # Catch failures from setup and interruption.
        DOWNLOAD_DIRECTORY.mkdir(exist_ok=True)  # Create the download folder.
        for leftover in DOWNLOAD_DIRECTORY.glob(
            "*.pdf.part"
        ):  # Find files from an interrupted run.
            leftover.unlink()  # Remove each partial file.
        with closing(
            initialize_database()
        ) as connection:  # Open one database for the whole run.
            for name in selected:  # Run each chosen job.
                logger.info("Starting %s", name)  # Announce the job.
                restarts = 0  # Count restarts that made no progress.
                while True:  # Repeat until the job finishes or the user stops it.
                    reached = (
                        progress["hub_page"],
                        progress["page"],
                        statistics.downloaded,
                    )  # Note where this attempt began.
                    try:  # Watch for browser problems.
                        tasks[name](connection)  # Run the job.
                    except (
                        sqlite3.Error,
                        OSError,
                    ):  # Disk and database problems will not fix themselves.
                        raise  # End the run.
                    except Exception as error:  # Anything else restarts the browser.
                        moved = (
                            progress["hub_page"],
                            progress["page"],
                            statistics.downloaded,
                        ) != reached  # Check for progress.
                        restarts = (
                            1 if moved else restarts + 1
                        )  # Reset the count after progress.
                        if (
                            restarts > MAXIMUM_RESTARTS
                        ):  # The problem is not going away.
                            logger.exception(
                                "%s stopped after %d restarts", name, MAXIMUM_RESTARTS
                            )  # Give up.
                            exit_code = 1  # Mark failure.
                            break  # Move to the next job.
                        logger.warning(
                            "Restarting %s: %s", name, str(error).split("\n")[0]
                        )  # Explain.
                        time.sleep(
                            min(restarts * 5, 60)
                        )  # Wait a little longer each time.
                    else:  # The job finished.
                        break  # Move to the next job.
    except (sqlite3.Error, OSError):  # Handle setup errors.
        logger.exception("Setup failed")  # Log the details.
        exit_code = 1  # Mark failure.
    finally:  # Always report what was done.
        log_summary(statistics)  # Show the totals.
    return exit_code  # Give the result to the shell.


if __name__ == "__main__":  # Run only when executed directly.
    sys.exit(main())  # Start the program and exit with its status.

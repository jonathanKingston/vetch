import assert from "node:assert/strict";

// Guard the whole context before navigating, including popups and observable
// dedicated worker requests. Static test servers never issue redirects.
export async function guardedPage(browser, base, run) {
  const context = await browser.newContext({
    locale: "en-US", reducedMotion: "reduce", serviceWorkers: "block",
  });
  const origin = new URL(base).origin;
  const blocked = new Set();
  const observed = new Set();
  const workers = new Set();
  const external = url => {
    const target = new URL(url);
    return !["data:", "about:"].includes(target.protocol) && target.origin !== origin;
  };
  function record(kind, url) {
    const message = kind + " " + url;
    if (!blocked.has(message)) console.error("BLOCKED external request", message);
    blocked.add(message);
  }
  context.on("request", request => {
    if (external(request.url())) observed.add(request.url());
  });
  context.on("page", page => page.on("worker", worker => workers.add(worker.url())));
  try {
    await context.route("**/*", route => {
      const request = route.request();
      if (!external(request.url())) return route.continue();
      // Never exempt automatic document navigations. Tests click only local
      // links. External documentation anchors can exist without a request.
      record(request.resourceType(), request.url());
      return route.abort("blockedbyclient");
    });
    await context.routeWebSocket("**/*", socket => {
      const url = new URL(socket.url());
      url.protocol = url.protocol === "wss:" ? "https:" : "http:";
      if (url.origin === origin) return socket.connectToServer();
      record("websocket", socket.url());
      return socket.close();
    });
    // A page CSP can reject an attempt before Playwright sees a request.
    await context.exposeBinding("reportBlockedURL", (_, url) => {
      if (/^https?:|^wss?:/.test(url) && external(url)) record("CSP", url);
    });
    await context.addInitScript(() => {
      document.addEventListener("securitypolicyviolation", event => {
        window.reportBlockedURL(event.blockedURI);
      });
    });
    const page = await context.newPage();
    page.setDefaultTimeout(6500);
    return await run(page, workers);
  } finally {
    await context.close();
    assert.deepEqual([...blocked, ...observed], [], "Automatic cross-origin traffic");
  }
}

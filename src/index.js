// CORS-injecting Worker for the parliamentwatch-data Workers Static Assets
// project. Fetches from the ASSETS binding (./docs), then attaches CORS
// headers to every response so the SansadSaar app (different origin) can
// fetch from this mirror.
//
// Why this exists instead of relying on `_headers`:
// CF Workers Static Assets does NOT process the `_headers` file the way
// CF Pages does (or the way the legacy GitHub-integrated CF Workers
// build did). When we migrated to wrangler-based cf-sync deploys, the
// `_headers` file got deployed AS A STATIC FILE rather than as routing
// config — so every cross-origin fetch from sansadsaar.naklitechie.com
// to *.naklitechie.com/{corpus}/meta.json started failing with the
// browser's "Failed to fetch" CORS block. Incognito users hit it first
// (no IDB cache to fall back on).
//
// Diagnosed 2026-05-16 11:45 UTC; the fix is this single Worker
// wrapping the assets handler.

const BIG_FILES = new Set(["/netas-data.tar.gz"]);
const RAW_BASE = "https://raw.githubusercontent.com/indiavotes/sansadsaar-proceedings-data/main/docs";

async function fetchFromGitHub(pathname, method) {
  const upstream = await fetch(RAW_BASE + pathname, { method, cf: { cacheTtl: 3600, cacheEverything: true } });
  const headers = new Headers();
  headers.set("Content-Type", "application/gzip");
  for (const h of ["Content-Length", "ETag", "Last-Modified"]) {
    const v = upstream.headers.get(h);
    if (v) headers.set(h, v);
  }
  headers.set("Cache-Control", "public, max-age=3600");
  return new Response(upstream.body, { status: upstream.status, headers });
}

export default {
  async fetch(request, env, ctx) {
    // Cheap preflight handler — never reach the assets fetch for OPTIONS.
    if (request.method === "OPTIONS") {
      return new Response(null, {
        status: 204,
        headers: {
          "Access-Control-Allow-Origin": "*",
          "Access-Control-Allow-Methods": "GET, HEAD, OPTIONS",
          "Access-Control-Allow-Headers": "*",
          "Access-Control-Max-Age": "86400",
          "Vary": "Origin",
        },
      });
    }

    // netas-data.tar.gz is over the 25 MiB Workers asset cap, so docs/.assetsignore keeps it out of
    // the upload and this Worker streams it from the public repo on GitHub (same URL for consumers).
    // Every cf-sync deploy failed on this file from 22 Nov to 3 Dec 2026.
    const url = new URL(request.url);
    const fromGitHub = BIG_FILES.has(url.pathname);
    const response = fromGitHub
      ? await fetchFromGitHub(url.pathname, request.method)
      : await env.ASSETS.fetch(request);

    // Clone response so we can mutate headers (CF responses are immutable
    // by default).
    const headers = new Headers(response.headers);
    headers.set("Access-Control-Allow-Origin", "*");
    headers.set("Access-Control-Allow-Methods", "GET, HEAD, OPTIONS");
    headers.set("Vary", "Origin");
    // Data host for apps, not for search: the ranked pages live on www.indiavotes.com.
    headers.set("X-Robots-Tag", "noindex");

    return new Response(response.body, {
      status: response.status,
      statusText: response.statusText,
      headers,
    });
  },
};

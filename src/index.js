// Serves /netas-data.tar.gz only (see run_worker_first in wrangler.toml). The file is over
// the 25 MiB Workers asset cap, so docs/.assetsignore keeps it out of the upload and this
// Worker streams it from the public repo on GitHub, at the same URL for consumers.
// Every other file is a free static asset with headers from docs/_headers.
const BIG_FILE = "/netas-data.tar.gz";
const RAW_BASE = "https://raw.githubusercontent.com/indiavotes/sansadsaar-proceedings-data/main/docs";

export default {
  async fetch(request) {
    const { pathname } = new URL(request.url);
    const headers = new Headers({
      "Access-Control-Allow-Origin": "*",
      "Access-Control-Allow-Methods": "GET, HEAD, OPTIONS",
      "Vary": "Origin",
      "X-Robots-Tag": "noindex",
    });
    if (request.method === "OPTIONS") return new Response(null, { status: 204, headers });
    if (pathname !== BIG_FILE) return new Response("Not found", { status: 404, headers });

    const upstream = await fetch(RAW_BASE + BIG_FILE, { method: request.method, cf: { cacheTtl: 3600, cacheEverything: true } });
    headers.set("Content-Type", "application/gzip");
    headers.set("Cache-Control", "public, max-age=3600");
    for (const h of ["Content-Length", "ETag", "Last-Modified"]) {
      const v = upstream.headers.get(h);
      if (v) headers.set(h, v);
    }
    return new Response(upstream.body, { status: upstream.status, headers });
  },
};

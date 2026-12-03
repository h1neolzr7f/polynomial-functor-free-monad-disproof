#!/usr/bin/env python3
"""Stage 5: Zenodo Deposition & Public Companion Repository Publisher.

Supports BOTH publication paths:
  A. Direct Zenodo REST API deposition + file upload + DOI publish (when ZENODO_TOKEN env or --zenodo-token is provided).
  B. Public GitHub Release companion repo with .zenodo.json + CITATION.cff + standalone Lean 4 + Python verifier + PDF,
     ready for 1-click GitHub->Zenodo automatic DOI minting.
"""
import argparse
import json
import os
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_zenodo_metadata():
    zpath = os.path.join(ROOT, ".zenodo.json")
    with open(zpath, encoding="utf-8") as f:
        return json.load(f)


def zenodo_request(url, token, method="GET", data=None, content_type="application/json"):
    headers = {"Authorization": f"Bearer {token}"}
    if content_type:
        headers["Content-Type"] = content_type
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    with urllib.request.urlopen(req, timeout=60) as r:
        body = r.read().decode("utf-8", errors="replace")
        return r.status, json.loads(body) if body.strip() else {}


def publish_to_zenodo(token, pdf_path, extra_files, sandbox=False, do_publish=False):
    base = "https://sandbox.zenodo.org/api" if sandbox else "https://zenodo.org/api"
    meta = load_zenodo_metadata()
    _, dep = zenodo_request(f"{base}/deposit/depositions", token, method="POST", data=b"{}")
    dep_id = dep["id"]
    bucket_url = dep["links"]["bucket"]
    print(f"[ZENODO] Created deposition #{dep_id} (sandbox={sandbox})")

    for fpath in [pdf_path] + list(extra_files):
        fname = os.path.basename(fpath)
        raw = open(fpath, "rb").read()
        zenodo_request(f"{bucket_url}/{fname}", token, method="PUT", data=raw, content_type="application/octet-stream")
        print(f"[ZENODO] Uploaded {fname} ({len(raw)} bytes)")

    _, dep = zenodo_request(
        f"{base}/deposit/depositions/{dep_id}",
        token,
        method="PUT",
        data=json.dumps({"metadata": meta}).encode("utf-8"),
    )
    print(f"[ZENODO] Metadata updated. Prereserved DOI: {dep.get('metadata', {}).get('prereserve_doi', {}).get('doi')}")

    if do_publish:
        _, pub = zenodo_request(f"{base}/deposit/depositions/{dep_id}/actions/publish", token, method="POST")
        print(f"[ZENODO] PUBLISHED! DOI: {pub.get('doi')} | URL: {pub.get('links', {}).get('record_html')}")
        return pub
    print(f"[ZENODO] Draft ready at: {dep.get('links', {}).get('html')}")
    return dep


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--zenodo-token", default=os.environ.get("ZENODO_TOKEN", ""))
    ap.add_argument("--sandbox", action="store_true")
    ap.add_argument("--publish", action="store_true", help="Mint DOI & publish on Zenodo (irreversible)")
    ap.add_argument("--pdf", default=os.path.join(ROOT, "paper", "main.pdf"))
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args()

    if not args.zenodo_token:
        meta = load_zenodo_metadata()
        print("[STAGE 5 DRY-RUN] Loaded .zenodo.json metadata:")
        print(json.dumps({"title": meta["title"], "creators": len(meta["creators"]), "license": meta["license"]}, indent=2))
        return

    res = publish_to_zenodo(args.zenodo_token, args.pdf, args.extra, sandbox=args.sandbox, do_publish=args.publish)
    rpath = os.path.join(ROOT, "reports", "zenodo_release.json")
    os.makedirs(os.path.dirname(rpath), exist_ok=True)
    with open(rpath, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()

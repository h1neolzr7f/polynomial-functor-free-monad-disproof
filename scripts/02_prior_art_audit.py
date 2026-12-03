#!/usr/bin/env python3
"""Stage 2: Primary-Source Academic & Platform Prior-Art Audit for mo-441514.

Audits 6 authoritative primary sources:
1. Left to Solve upstream Git tree (statements/mo-441514.lean vs proofs/mo-441514.lean)
2. Left to Solve live /api/pending earliest-PR check
3. MathOverflow Question 441514 live StackExchange API metadata (answers & comments)
4. Zenodo REST API (existing preprints / DOIs)
5. arXiv Atom API (math.CT / cs.LO preprints)
6. OpenAlex & Crossref Scholarly APIs (peer-reviewed literature & BibTeX DOI verification)
"""
import argparse
from datetime import datetime, timezone
import gzip
import io
import json
import os
import socket
import subprocess
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET


def build_opener():
    handlers = []
    if not os.environ.get("HTTPS_PROXY") and not os.environ.get("https_proxy"):
        try:
            with socket.create_connection(("127.0.0.1", 7897), timeout=0.3):
                handlers.append(urllib.request.ProxyHandler({
                    "http": "http://127.0.0.1:7897",
                    "https": "http://127.0.0.1:7897",
                }))
        except Exception:
            pass
    return urllib.request.build_opener(*handlers)


OPENER = build_opener()


def http_get(url: str, timeout: int = 20) -> str:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "litang-academic-publish/1.0 (https://github.com/h1neolzr7f)"},
    )
    with OPENER.open(req, timeout=timeout) as r:
        raw = r.read()
        if raw[:2] == b"\x1f\x8b":
            raw = gzip.GzipFile(fileobj=io.BytesIO(raw)).read()
        return raw.decode("utf-8", errors="replace")


def audit_lefttosolve(pid: str, bare_dir: str, base_sha: str) -> dict:
    has_stmt = None
    has_proof = None
    if bare_dir and os.path.isdir(bare_dir):
        has_stmt = bool(subprocess.run(
            ["git", "--git-dir", bare_dir, "ls-tree", base_sha, f"statements/{pid}.lean"],
            capture_output=True, text=True, timeout=15,
        ).stdout.strip())
        has_proof = bool(subprocess.run(
            ["git", "--git-dir", bare_dir, "ls-tree", base_sha, f"proofs/{pid}.lean"],
            capture_output=True, text=True, timeout=15,
        ).stdout.strip())
    pending = {}
    try:
        u = f"https://lefttosolve.com/api/pending?view=earliest&paths=proofs/{pid}.lean&by=h1neolzr7f"
        pending = json.loads(http_get(u, timeout=15))
    except Exception as e:
        pending = {"error": str(e)}
    return {
        "upstream_commit_checked": base_sha,
        "statement_exists_on_main": has_stmt,
        "proof_merged_on_main": has_proof,
        "competing_pending_prs": pending.get("earliest", {}),
        "pending_as_of": pending.get("asOf"),
    }


def audit_mathoverflow(qid: int) -> dict:
    try:
        q = json.loads(http_get(
            f"https://api.stackexchange.com/2.3/questions/{qid}?site=mathoverflow", timeout=20
        ))["items"][0]
        ans = json.loads(http_get(
            f"https://api.stackexchange.com/2.3/questions/{qid}/answers?site=mathoverflow", timeout=20
        ))["items"]
        coms = json.loads(http_get(
            f"https://api.stackexchange.com/2.3/questions/{qid}/comments?site=mathoverflow", timeout=20
        ))["items"]
        return {
            "question_id": qid,
            "title": q.get("title"),
            "author": q.get("owner", {}).get("display_name"),
            "creation_utc": datetime.fromtimestamp(q["creation_date"], tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "is_answered": q.get("is_answered"),
            "answer_count": len(ans),
            "comment_count": len(coms),
            "comment_authors": [c.get("owner", {}).get("display_name") for c in coms],
            "link": q.get("link"),
        }
    except Exception as e:
        return {"question_id": qid, "error": str(e)}


def audit_zenodo(queries: list[str]) -> list[dict]:
    hits = []
    for q in queries:
        try:
            url = f"https://zenodo.org/api/records?q={urllib.parse.quote(q)}&size=8"
            data = json.loads(http_get(url, timeout=30))
            for rec in data.get("hits", {}).get("hits", []):
                md = rec.get("metadata", {})
                hits.append({
                    "query": q,
                    "doi": rec.get("doi"),
                    "title": md.get("title"),
                    "publication_date": md.get("publication_date"),
                    "creators": [c.get("name") for c in md.get("creators", [])[:4]],
                })
        except Exception as e:
            hits.append({"query": q, "error": str(e)})
    return hits


def audit_arxiv(queries: list[str]) -> list[dict]:
    hits = []
    ns = {"a": "http://www.w3.org/2005/Atom"}
    for q in queries:
        try:
            url = f"https://export.arxiv.org/api/query?search_query={urllib.parse.quote(q)}&max_results=6"
            root = ET.fromstring(http_get(url, timeout=20))
            for entry in root.findall("a:entry", ns):
                hits.append({
                    "query": q,
                    "id": (entry.findtext("a:id", "", ns) or "").strip(),
                    "title": " ".join((entry.findtext("a:title", "", ns) or "").split()),
                    "published": (entry.findtext("a:published", "", ns) or "")[:10],
                    "authors": [(au.findtext("a:name", "", ns) or "") for au in entry.findall("a:author", ns)[:5]],
                })
        except Exception as e:
            hits.append({"query": q, "error": str(e)})
    return hits


def audit_openalex(query: str) -> list[dict]:
    hits = []
    try:
        url = f"https://api.openalex.org/works?search={urllib.parse.quote(query)}&per-page=6&mailto=dinglitangking@gmail.com"
        data = json.loads(http_get(url, timeout=25))
        for w in data.get("results", []):
            hits.append({
                "title": w.get("title"),
                "year": w.get("publication_year"),
                "doi": w.get("doi"),
                "authors": [a.get("author", {}).get("display_name") for a in w.get("authorships", [])[:5]],
            })
    except Exception as e:
        hits.append({"error": str(e)})
    return hits


def verify_crossref_dois(dois: list[str]) -> list[dict]:
    verified = []
    for doi in dois:
        time.sleep(0.35)
        try:
            url = f"https://api.crossref.org/works/{urllib.parse.quote(doi)}"
            msg = json.loads(http_get(url, timeout=20))["message"]
            verified.append({
                "doi": doi,
                "status": "VERIFIED",
                "title": (msg.get("title") or [""])[0],
                "container": (msg.get("container-title") or [""])[0],
                "volume": msg.get("volume"),
                "issue": msg.get("issue"),
                "page": msg.get("page"),
                "year": (msg.get("published", {}).get("date-parts") or [[None]])[0][0],
            })
        except Exception as e:
            verified.append({"doi": doi, "status": "ERROR", "error": str(e)})
    return verified


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--problem-id", default="mo-441514")
    ap.add_argument("--out", default="reports/prior_art_report.json")
    ap.add_argument("--bare-dir", default=os.environ.get("OMA_BARE_DIR", ""))
    ap.add_argument("--base-sha", default="29f946d4efcaf4e1e9ed52160fa9005c7bcde8b3")
    args = ap.parse_args()

    dois_to_verify = [
        "10.1017/S0305004112000394",      # Gambino & Kock (2013), Polynomial functors and polynomial monads
        "10.1093/imrn/rnq068",            # Kock (2011), Polynomial Functors and Trees
        "10.1016/j.tcs.2005.06.002",      # Abbott, Altenkirch & Ghani (2005), Containers
        "10.1017/S0004972700006353",      # Kelly (1980), Transfinite constructions for free algebras
        "10.1007/978-1-4757-4721-8",      # Mac Lane (1998), Categories for the Working Mathematician
        "10.4204/EPTCS.207.5",            # Ahman & Uustalu (2016), Directed Containers as Categories
        "10.1007/978-3-030-79876-5_37",   # de Moura & Ullrich (2021), Lean 4
        "10.1145/3372885.3373824",        # The mathlib Community (2020)
    ]

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": args.problem_id,
        "lefttosolve_primary_audit": audit_lefttosolve(args.problem_id, args.bare_dir, args.base_sha),
        "mathoverflow_primary_audit": audit_mathoverflow(441514),
        "zenodo_records": audit_zenodo([
            '"polynomial monad" "quine"',
            "mo-441514",
        ]),
        "arxiv_preprints": audit_arxiv([
            'all:"polynomial monad" AND all:"quine"',
            'id:2312.00990',
        ]),
        "openalex_works": audit_openalex("polynomial functors polynomial monads free monad"),
        "crossref_bibtex_verification": verify_crossref_dois(dois_to_verify),
    }
    os.makedirs(os.path.dirname(args.out) or ".", exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()

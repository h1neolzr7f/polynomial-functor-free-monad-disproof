#!/usr/bin/env python3
"""Stage 4: Compile LaTeX paper via tectonic + automated PDF quality checks & PNG previews."""
import os
import socket
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX_PATH = sys.argv[1] if len(sys.argv) > 1 else os.path.join(ROOT, "paper", "main.tex")
OUT_DIR = os.path.dirname(TEX_PATH)
PDF_PATH = os.path.splitext(TEX_PATH)[0] + ".pdf"
PREVIEW_DIR = os.path.join(ROOT, "reports", "pdf_preview")


def main():
    env = os.environ.copy()
    env["PATH"] = os.path.expanduser("~/.local/bin") + ":" + env.get("PATH", "")
    if not env.get("HTTPS_PROXY") and not env.get("https_proxy"):
        try:
            with socket.create_connection(("127.0.0.1", 7897), timeout=0.3):
                env["HTTP_PROXY"] = "http://127.0.0.1:7897"
                env["HTTPS_PROXY"] = "http://127.0.0.1:7897"
        except Exception:
            pass
    r = subprocess.run(
        ["tectonic", "-X", "compile", TEX_PATH, "--outdir", OUT_DIR, "--keep-logs"],
        env=env, timeout=300,
    )
    if r.returncode != 0:
        sys.exit(r.returncode)

    assert os.path.isfile(PDF_PATH), f"PDF missing: {PDF_PATH}"
    info = subprocess.run(["pdfinfo", PDF_PATH], capture_output=True, text=True, check=True).stdout
    print("=== PDFINFO ===")
    print(info)

    log_path = os.path.splitext(TEX_PATH)[0] + ".log"
    if os.path.isfile(log_path):
        log_txt = open(log_path, encoding="utf-8", errors="replace").read()
        bad = [l for l in log_txt.splitlines() if "Undefined" in l or "Multiply defined" in l or "LaTeX Error" in l]
        if bad:
            print("WARNINGS/ERRORS in LaTeX log:", "\n".join(bad[:15]), file=sys.stderr)
            sys.exit(1)

    os.makedirs(PREVIEW_DIR, exist_ok=True)
    for f in os.listdir(PREVIEW_DIR):
        if f.endswith(".png"):
            os.remove(os.path.join(PREVIEW_DIR, f))
    subprocess.run(["pdftoppm", "-png", "-r", "150", PDF_PATH, os.path.join(PREVIEW_DIR, "page")], check=True)
    pages = sorted(f for f in os.listdir(PREVIEW_DIR) if f.endswith(".png"))
    print(f"[STAGE 4 OK] Compiled {PDF_PATH} ({os.path.getsize(PDF_PATH)} bytes), rendered {len(pages)} preview pages.")


if __name__ == "__main__":
    main()

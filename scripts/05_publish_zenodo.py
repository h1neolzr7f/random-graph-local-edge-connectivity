#!/usr/bin/env python3
"""Stage 5: Zenodo Deposition & Public Companion Repository Publisher.

Supports BOTH publication paths:
  A. Direct Zenodo REST API deposition + file upload + DOI publish (when ZENODO_TOKEN env or --zenodo-token is provided).
  B. Public GitHub Release companion repo with .zenodo.json + CITATION.cff + standalone Lean 4 + Python verifier + PDF,
     ready for 1-click GitHub->Zenodo automatic DOI minting (https://zenodo.org/account/settings/github/).
"""
import argparse
import json
import os
import sys
import urllib.error
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def build_zenodo_metadata(github_user="h1neolzr7f", repo_name="hamming-h46-metric-dimension"):
    return {
        "title": "A Formally Verified Proof that the Metric Dimension of the Hamming Graph H(4,6) is 10",
        "upload_type": "publication",
        "publication_type": "preprint",
        "publication_date": "2026-12-03",
        "creators": [
            {"name": "litangking", "affiliation": "理塘学术俱乐部", "orcid": "0009-0004-8721-354X"},
            {"name": "bian, yv", "affiliation": "理塘学术俱乐部", "orcid": "0009-0002-6149-1264"},
            {"name": "bei, hanhai", "affiliation": "理塘学术俱乐部", "orcid": "0009-0002-3372-995X"},
            {"name": "freeman", "affiliation": "理塘学术俱乐部", "orcid": "0009-0004-0913-7297"},
            {"name": "12gg", "affiliation": "理塘学术俱乐部", "orcid": "0009-0001-2046-7703"},
            {"name": "SANG, YAN", "affiliation": "理塘学术俱乐部", "orcid": "0009-0001-8935-8572"},
            {"name": "JKLORI", "affiliation": "理塘学术俱乐部", "orcid": "0009-0003-8860-3972"},
        ],
        "description": (
            "<p>We prove that the exact metric dimension of the four-dimensional senary Hamming graph "
            "H(4,6) = K_6^{\\square 4} is 10, settling MathOverflow Question 514640.</p>"
            "<p><strong>Upper bound:</strong> An explicit 10-word resolving set W_10 (an inclusion-minimal "
            "distance-3 code in H(4,6)) certified injective on all 1,296 vertices via a kernel-verified "
            "depth-11 balanced binary search tree.</p>"
            "<p><strong>Lower bound:</strong> Base-5 fiber linearization and a special-fiber acyclicity theorem "
            "(the bipartite graph between coordinates and empty/singleton fibers must be a forest) collapse the "
            "6^36 search space modulo S_4 x S_9 to exactly 275 canonical profiles, refuted by a 7,066-token "
            "row-symmetry-reduced MRV certificate.</p>"
            "<p><strong>Verification:</strong> Complete 3,720-line Lean 4.33.1 + Mathlib proof checked strictly "
            "inside the Lean kernel (zero sorry, zero native_decide, standard axioms propext/Classical.choice/Quot.sound) "
            "with an independent Python verifier replaying all 839,160 vertex pairs and all 275 refutation trees in 0.20s.</p>"
        ),
        "access_right": "open",
        "license": "cc-by-4.0",
        "keywords": [
            "metric dimension",
            "Hamming graph",
            "H(4,6)",
            "resolving set",
            "combinatorics",
            "Lean 4",
            "formal verification",
            "certified computation",
        ],
        "related_identifiers": [
            {
                "identifier": f"https://github.com/{github_user}/{repo_name}",
                "relation": "isSupplementedBy",
                "scheme": "url",
            },
            {
                "identifier": "https://mathoverflow.net/questions/514640",
                "relation": "references",
                "scheme": "url",
            },
        ],
        "notes": (
            "Statement formalized in Lean 4 by @joce as OMA.S_mo_514640.main in "
            "lefttosolve2/open-math-agents (PR #124876). Proof SHA-256: "
            "aee31ec7201afb2661a057cac7b252619f8f97a8b31fcadcaa7d504169d359ee."
        ),
    }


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
    meta = build_zenodo_metadata()
    # 1. Create empty deposition
    _, dep = zenodo_request(f"{base}/deposit/depositions", token, method="POST", data=b"{}")
    dep_id = dep["id"]
    bucket_url = dep["links"]["bucket"]
    print(f"[ZENODO] Created deposition #{dep_id} (sandbox={sandbox})")

    # 2. Upload PDF and companion artifacts
    for fpath in [pdf_path] + list(extra_files):
        fname = os.path.basename(fpath)
        raw = open(fpath, "rb").read()
        zenodo_request(f"{bucket_url}/{fname}", token, method="PUT", data=raw, content_type="application/octet-stream")
        print(f"[ZENODO] Uploaded {fname} ({len(raw)} bytes)")

    # 3. Attach metadata
    _, dep = zenodo_request(
        f"{base}/deposit/depositions/{dep_id}",
        token,
        method="PUT",
        data=json.dumps({"metadata": meta}).encode("utf-8"),
    )
    print(f"[ZENODO] Metadata updated. Prereserved DOI: {dep.get('metadata', {}).get('prereserve_doi', {}).get('doi')}")

    if do_publish:
        _, pub = zenodo_request(f"{base}/deposit/depositions/{dep_id}/actions/publish", token, method="POST")
        print(f"[ZENODO] PUBLISHED!! DOI: {pub.get('doi')} | URL: {pub.get('links', {}).get('record_html')}")
        return pub
    else:
        print(f"[ZENODO] Draft ready at: {dep.get('links', {}).get('html')}")
        return dep


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write-meta", action="store_true", help="Write .zenodo.json and CITATION.cff")
    ap.add_argument("--out-dir", default=ROOT)
    ap.add_argument("--zenodo-token", default=os.environ.get("ZENODO_TOKEN", ""))
    ap.add_argument("--sandbox", action="store_true")
    ap.add_argument("--publish", action="store_true", help="Actually mint DOI & publish on Zenodo (irreversible!)")
    ap.add_argument("--pdf", default=os.path.join(ROOT, "paper", "main.pdf"))
    ap.add_argument("--extra", nargs="*", default=[])
    args = ap.parse_args()

    if args.write_meta:
        zmeta = build_zenodo_metadata()
        zpath = os.path.join(args.out_dir, ".zenodo.json")
        with open(zpath, "w", encoding="utf-8") as f:
            json.dump(zmeta, f, indent=2, ensure_ascii=False)
        cff = (
            "cff-version: 1.2.0\n"
            "message: \"If you use this formally verified proof or preprint, please cite it as below.\"\n"
            "type: article\n"
            "title: \"A Formally Verified Proof that the Metric Dimension of the Hamming Graph H(4,6) is 10\"\n"
            "authors:\n"
            "  - alias: \"h1neolzr7f\"\n"
            "    name-particle: \"\"\n"
            "    family-names: \"h1neolzr7f\"\n"
            "date-released: \"2026-12-03\"\n"
            "version: \"1.0.0\"\n"
            "license: \"CC-BY-4.0\"\n"
            "repository-code: \"https://github.com/h1neolzr7f/hamming-h46-metric-dimension\"\n"
            "keywords:\n"
            "  - metric dimension\n"
            "  - Hamming graph\n"
            "  - Lean 4\n"
            "  - formal verification\n"
        )
        cpath = os.path.join(args.out_dir, "CITATION.cff")
        with open(cpath, "w", encoding="utf-8") as f:
            f.write(cff)
        print(f"[STAGE 5] Wrote {zpath} and {cpath}")

    if args.zenodo_token:
        res = publish_to_zenodo(args.zenodo_token, args.pdf, args.extra, sandbox=args.sandbox, do_publish=args.publish)
        rpath = os.path.join(ROOT, "reports", "zenodo_release.json")
        os.makedirs(os.path.dirname(rpath), exist_ok=True)
        with open(rpath, "w", encoding="utf-8") as f:
            json.dump(res, f, indent=2, ensure_ascii=False)


if __name__ == "__main__":
    main()

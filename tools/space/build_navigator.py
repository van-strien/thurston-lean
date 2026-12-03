#!/usr/bin/env python3
"""Build the static HF Space for the v22 Proof Verification Map.

Reads v22_dag.json and audit_overlay_v22.json, merges Lean coverage, multi-model
audits, and citation maturity/verification grades, and generates:
  - space/index.html      (self-contained static web app)
  - space/README.md       (HF Static Space metadata & overview)
  - space/nodes.jsonl     (tabular export for HF Dataset Viewer)
  - space/citations.jsonl (tabular export for HF Dataset Viewer)
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from typing import Any


ENV_DISPLAY = {
    "thmA": "Theorem A",
    "thmB": "Theorem B",
    "thmC": "Theorem C",
    "thmD": "Theorem D",
    "thmE": "Theorem E",
    "lemma": "Lemma",
    "prop": "Proposition",
    "theorem": "Theorem",
    "remark": "Remark",
    "definition": "Definition",
    "pushforwardlemma": "Lemma",
    "matrixlemma": "Lemma",
    "analyticprep": "Lemma",
}

SUPP_ENVS = {"pushforwardlemma", "matrixlemma", "analyticprep"}
UNNUMBERED_ENVS = {"thmA", "thmB", "thmC", "thmD", "thmE"}


def extract_balanced_bracket(text: str, start_idx: int) -> tuple[str, int]:
    """Extract content inside balanced [...] starting at start_idx (which points to '[')."""
    if start_idx >= len(text) or text[start_idx] != "[":
        return "", start_idx
    depth = 0
    brace_depth = 0
    for i in range(start_idx, len(text)):
        ch = text[i]
        if ch == "{":
            brace_depth += 1
        elif ch == "}":
            brace_depth = max(0, brace_depth - 1)
        elif ch == "[" and brace_depth == 0:
            depth += 1
        elif ch == "]" and brace_depth == 0:
            depth -= 1
            if depth == 0:
                return text[start_idx + 1 : i], i + 1
    return "", start_idx


def extract_statement_parts(statement_tex: str, env: str) -> tuple[str, str]:
    """Extract optional bracketed title and inner body from statement_tex."""
    s = statement_tex.strip()
    begin_pat = re.compile(r"^\\begin\{" + re.escape(env) + r"\}")
    m = begin_pat.match(s)
    opt_title = ""
    body = s
    if m:
        pos = m.end()
        while pos < len(s) and s[pos] in " \t":
            pos += 1
        if pos < len(s) and s[pos] == "[":
            opt_title, pos = extract_balanced_bracket(s, pos)
        body = s[pos:]
        end_tag = f"\\end{{{env}}}"
        if body.rstrip().endswith(end_tag):
            body = body.rstrip()[: -len(end_tag)]
    body = re.sub(r"^\s*\\label\{[^}]+\}\s*", "", body)
    return opt_title.strip(), body.strip()


def latex_accents_to_unicode(text: str) -> str:
    """Convert common LaTeX accent commands and punctuation to clean Unicode."""
    replacements = [
        (r"\\'e", "é"),
        (r"\\'E", "É"),
        (r"\\'a", "á"),
        (r"\\'o", "ó"),
        (r"\\'i", "í"),
        (r"\\'{\\i}", "í"),
        (r'\\"o', "ö"),
        (r'\\"u', "ü"),
        (r'\\"a', "ä"),
        (r'\\"O', "Ö"),
        (r'\\"U', "Ü"),
        (r"\\`e", "è"),
        (r"\\`a", "à"),
        (r"\\^o", "ô"),
        (r"\\^e", "ê"),
        (r"\\c\{c\}", "ç"),
        (r"\\S", "§"),
        (r"---", "—"),
        (r"--", "–"),
        (r"~", " "),
        (r"\\%", "%"),
        (r"\\&", "&"),
        (r"\\_", "_"),
    ]
    out = text
    for pat, rep in replacements:
        out = re.sub(pat, rep, out)
    return out


def clean_title_text(raw_title: str, id_to_label: dict[str, str], bib_tags: dict[str, str]) -> str:
    """Turn a LaTeX optional theorem title into clean display text."""
    if not raw_title:
        return ""
    s = raw_title

    def _rep_cite(m: re.Match[str]) -> str:
        pin = (m.group(1) or "").strip()
        keys = [k.strip() for k in m.group(2).split(",") if k.strip()]
        tags = [bib_tags.get(k, k) for k in keys]
        tag_str = ", ".join(tags)
        return f"[{tag_str}, {pin}]" if pin else f"[{tag_str}]"

    s = re.sub(r"\{\s*\\cite(?:\[([^\]]*)\])?\{([^}]+)\}\s*\}", _rep_cite, s)
    s = re.sub(r"\\cite(?:\[([^\]]*)\])?\{([^}]+)\}", _rep_cite, s)

    def _rep_ref(m: re.Match[str]) -> str:
        target = m.group(1).strip()
        return id_to_label.get(target, target)

    s = re.sub(r"\\ref\{([^}]+)\}", _rep_ref, s)
    s = re.sub(r"\\emph\{([^}]*)\}", r"\1", s)
    s = re.sub(r"\\textbf\{([^}]*)\}", r"\1", s)
    s = latex_accents_to_unicode(s)
    s = re.sub(r"\b(Proposition|Lemma|Theorem|Remark|Definition)\s+\1\b", r"\1", s)
    return re.sub(r"\s+", " ", s).strip()


def format_bib_html(raw: str, bib_tags: dict[str, str]) -> tuple[str, str]:
    """Return (plain_text, safe_html) from a LaTeX bibliography raw string."""
    s = raw.strip()
    links: list[tuple[str, str]] = []

    def _hold_href(m: re.Match[str]) -> str:
        url = m.group(1).replace(r"\%", "%").strip()
        label = m.group(2).strip()
        links.append((url, label))
        return f"@@HREF{len(links)-1}@@"

    s = re.sub(r"\\href\{([^}]+)\}\{([^}]+)\}", _hold_href, s)

    def _rep_cite(m: re.Match[str]) -> str:
        keys = [k.strip() for k in m.group(1).split(",") if k.strip()]
        return "[" + ", ".join(bib_tags.get(k, k) for k in keys) + "]"

    s = re.sub(r"\\cite\{([^}]+)\}", _rep_cite, s)
    s = latex_accents_to_unicode(s)

    plain = re.sub(r"\\emph\{([^}]*)\}", r"\1", s)
    plain = re.sub(r"\\textbf\{([^}]*)\}", r"\1", plain)
    plain = re.sub(r"\\textit\{([^}]*)\}", r"\1", plain)
    for idx, (_url, label) in enumerate(links):
        plain = plain.replace(f"@@HREF{idx}@@", label)
    plain = re.sub(r"\s+", " ", plain).strip()

    def esc(t: str) -> str:
        return (
            t.replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
            .replace('"', "&quot;")
        )

    token_re = re.compile(r"\\(emph|textbf|textit)\{([^}]*)\}|@@HREF(\d+)@@")
    parts: list[str] = []
    pos = 0
    for m in token_re.finditer(s):
        if m.start() > pos:
            parts.append(esc(s[pos : m.start()]))
        if m.group(1):
            cmd, inner = m.group(1), esc(m.group(2))
            if cmd in ("emph", "textit"):
                parts.append(f"<em>{inner}</em>")
            else:
                parts.append(f"<strong>{inner}</strong>")
        else:
            idx = int(m.group(3))
            url, label = links[idx]
            parts.append(
                f'<a href="{esc(url)}" target="_blank" rel="noopener noreferrer" class="inline-bib-link">{esc(label)}</a>'
            )
        pos = m.end()
    if pos < len(s):
        parts.append(esc(s[pos:]))
    html = "".join(parts)
    return plain, html


def classify_link(url: str) -> str:
    """Label an external URL for compact pill rendering."""
    low = url.lower()
    if "arxiv.org" in low:
        return "arXiv"
    if "doi.org" in low:
        return "DOI"
    if low.endswith(".pdf"):
        return "PDF"
    if "springer.com" in low or "cambridge.org" in low or "ems.press" in low:
        return "Publisher"
    if "theses.fr" in low:
        return "Thesis"
    return "Link"


def infer_citation_maturity(raw: str) -> tuple[str, int | None]:
    """Deterministic fallback maturity classification for bib entries not in overlay."""
    low = raw.lower()
    years = [int(y) for y in re.findall(r"\b(19\d{2}|20\d{2})\b", raw)]
    pub_year = years[0] if years else None

    unpublished_markers = (
        "unpublished",
        "manuscript",
        "lecture notes",
        "talk,",
        "conference abstract",
        "conference slides",
        "phd thesis",
        "ph.d. thesis",
        "habilitation",
        "announced in",
    )
    if any(tok in low for tok in unpublished_markers):
        return "unpublished_notes", pub_year

    if "arxiv:" in low and (pub_year is None or pub_year >= 2022):
        if pub_year is not None and pub_year <= 2006:
            return "classic_20y", pub_year
        if pub_year is not None and pub_year <= 2021:
            return "refereed_5_20y", pub_year
        return "recent_preprint", pub_year

    if pub_year is not None:
        if pub_year <= 2006:
            return "classic_20y", pub_year
        if pub_year <= 2021:
            return "refereed_5_20y", pub_year
        return "recent_preprint", pub_year

    return "unpublished_notes", None


def compute_trust_bucket(lean_status: str, audit_verdict: str) -> str:
    """Map Lean status + audit verdict to the 6 primary trust buckets."""
    if lean_status == "proved_lean":
        return "proved_lean"
    if lean_status in ("lean_from_interface", "partial_lean"):
        return "lean_interface"
    if audit_verdict == "SOLID":
        return "audited_solid"
    if audit_verdict == "MINOR_SLIP":
        return "minor_slip"
    if audit_verdict == "NEEDS_BRIDGE":
        return "needs_bridge"
    return "pending"


def safe_json_for_script(obj: Any) -> str:
    """Serialize JSON safely for embedding inside an HTML <script> tag."""
    raw = json.dumps(obj, ensure_ascii=False, separators=(",", ":"))
    return (
        raw.replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("&", "\\u0026")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def build_merged_payload(dag: dict[str, Any], overlay: dict[str, Any]) -> dict[str, Any]:
    """Merge v22_dag.json and audit_overlay_v22.json into a clean navigator payload."""
    meta = overlay.get("meta", {})
    lean_repo_url = meta.get("lean_repo_url", "").rstrip("/")
    lean_browse_url = (
        f"{lean_repo_url.replace('/blob/', '/tree/', 1)}/Thurston"
        if "/blob/" in lean_repo_url
        else lean_repo_url
    )
    lean_cov = overlay.get("lean_coverage", {})
    audits = overlay.get("audits", {})
    raw_cite_grades = overlay.get("citation_grades", {})

    bib_raw = dag.get("bibliography", {})
    bib_tags = {k: v.get("tag", k) for k, v in bib_raw.items()}
    tag_to_bib_key = {v.get("tag", k): k for k, v in bib_raw.items()}

    cite_grades: dict[str, dict[str, Any]] = {}
    for k, grade in raw_cite_grades.items():
        resolved_key = k if k in bib_raw else tag_to_bib_key.get(k, k)
        cite_grades[resolved_key] = grade

    main_counter: dict[Any, int] = {}
    supp_counter: dict[Any, int] = {}
    id_to_label: dict[str, str] = {}
    for n in dag["nodes"]:
        sec = n.get("section_num")
        env = n.get("env", "lemma")
        if env in UNNUMBERED_ENVS:
            label = ENV_DISPLAY[env]
        elif env in SUPP_ENVS:
            supp_counter[sec] = supp_counter.get(sec, 0) + 1
            letter = chr(ord("A") + supp_counter[sec] - 1)
            label = f"{ENV_DISPLAY[env]} {sec}.{letter}"
        else:
            main_counter[sec] = main_counter.get(sec, 0) + 1
            label = f"{ENV_DISPLAY.get(env, env.title())} {sec}.{main_counter[sec]}"
        id_to_label[n["id"]] = label

    dependents_map: dict[str, list[str]] = {n["id"]: [] for n in dag["nodes"]}
    for n in dag["nodes"]:
        for dep_id in n.get("dep_nodes", []):
            if dep_id in dependents_map and n["id"] not in dependents_map[dep_id]:
                dependents_map[dep_id].append(n["id"])

    bib_cited_by: dict[str, list[dict[str, str]]] = {k: [] for k in bib_raw}

    nodes: list[dict[str, Any]] = []
    for idx, n in enumerate(dag["nodes"]):
        nid = n["id"]
        env = n.get("env", "lemma")
        opt_title, stmt_body = extract_statement_parts(n.get("statement_tex", ""), env)
        raw_title = opt_title or n.get("title", "")
        display_title = clean_title_text(raw_title, id_to_label, bib_tags)
        display_label = id_to_label[nid]

        lean_info = lean_cov.get(nid)
        lean_status = lean_info["status"] if lean_info else "none"
        lean_files = []
        if lean_info:
            for f in lean_info.get("files", []):
                path = f["path"].lstrip("/")
                lean_files.append(
                    {
                        "path": path,
                        "decl": f.get("decl", ""),
                        "note": f.get("note", ""),
                        "url": f"{lean_repo_url}/{path}" if lean_repo_url else path,
                    }
                )

        audit_info = audits.get(nid)
        audit_verdict = audit_info["verdict"] if audit_info else "PENDING"
        audit_obj = (
            {
                "verdict": audit_verdict,
                "models": audit_info.get("models", []),
                "summary": audit_info.get("summary", ""),
                "confirmed_issues": audit_info.get("confirmed_issues", []),
            }
            if audit_info
            else {
                "verdict": "PENDING",
                "models": [],
                "summary": "",
                "confirmed_issues": [],
            }
        )

        trust_bucket = compute_trust_bucket(lean_status, audit_verdict)

        cites_clean: list[dict[str, str]] = []
        seen_cites: set[tuple[str, str]] = set()
        for c in n.get("cites", []):
            ck = c["key"]
            pin = latex_accents_to_unicode(c.get("pinpoint", "")).strip()
            if (ck, pin) in seen_cites:
                continue
            seen_cites.add((ck, pin))
            cites_clean.append({"key": ck, "pinpoint": pin})
            if ck in bib_cited_by:
                bib_cited_by[ck].append(
                    {
                        "node_id": nid,
                        "label": display_label,
                        "title": display_title,
                        "pinpoint": pin,
                    }
                )

        nodes.append(
            {
                "index": idx,
                "id": nid,
                "label": display_label,
                "env": env,
                "title": display_title,
                "section_num": n.get("section_num"),
                "section_title": latex_accents_to_unicode(n.get("section_title", "")),
                "section_label": n.get("section_label", ""),
                "start_line": n.get("start_line"),
                "end_line": n.get("end_line"),
                "has_proof": bool(n.get("has_proof")),
                "statement_body": stmt_body,
                "statement_tex": n.get("statement_tex", ""),
                "proof_title": n.get("proof_title", ""),
                "proof_tex": n.get("proof_tex", ""),
                "dep_nodes": list(n.get("dep_nodes", [])),
                "dependents": dependents_map[nid],
                "other_refs": list(n.get("other_refs", [])),
                "cites": cites_clean,
                "lean_status": lean_status,
                "lean_files": lean_files,
                "audit": audit_obj,
                "trust_bucket": trust_bucket,
            }
        )

    citations: list[dict[str, Any]] = []
    for key, entry in bib_raw.items():
        raw = entry.get("raw", "")
        tag = entry.get("tag", key)
        urls = [u.replace(r"\%", "%") for u in entry.get("urls", [])]
        non_orcid_urls = [u for u in urls if "orcid.org" not in u.lower()]
        primary_url = non_orcid_urls[0] if non_orcid_urls else (urls[0] if urls else "")
        plain, html = format_bib_html(raw, bib_tags)

        grade = cite_grades.get(key)
        inferred_mat, pub_year = infer_citation_maturity(raw)
        if grade:
            maturity = grade.get("maturity", inferred_mat)
            checked = grade.get("checked", "cited_only")
            note = grade.get("note", "")
            maturity_inferred = False
        else:
            maturity = inferred_mat
            checked = "cited_only"
            note = ""
            maturity_inferred = True

        by_node: dict[str, dict[str, Any]] = {}
        for item in bib_cited_by.get(key, []):
            nid = item["node_id"]
            if nid not in by_node:
                by_node[nid] = {
                    "node_id": nid,
                    "label": item["label"],
                    "title": item["title"],
                    "pinpoints": [item["pinpoint"]] if item["pinpoint"] else [],
                }
            elif item["pinpoint"] and item["pinpoint"] not in by_node[nid]["pinpoints"]:
                by_node[nid]["pinpoints"].append(item["pinpoint"])

        citations.append(
            {
                "key": key,
                "tag": tag,
                "year": pub_year,
                "plain": plain,
                "html": html,
                "raw": raw,
                "urls": urls,
                "primary_url": primary_url,
                "link_label": classify_link(primary_url) if primary_url else "",
                "maturity": maturity,
                "maturity_inferred": maturity_inferred,
                "checked": checked,
                "note": note,
                "cited_by": list(by_node.values()),
            }
        )

    sec_counts: dict[Any, int] = {}
    for n in nodes:
        sec_counts[n["section_num"]] = sec_counts.get(n["section_num"], 0) + 1
    sections = []
    for s in dag.get("sections", []):
        sections.append(
            {
                "num": s.get("num"),
                "title": latex_accents_to_unicode(s.get("title", "")),
                "label": s.get("label", ""),
                "line": s.get("line"),
                "node_count": sec_counts.get(s.get("num"), 0),
            }
        )

    bucket_order = [
        "proved_lean",
        "lean_interface",
        "audited_solid",
        "minor_slip",
        "needs_bridge",
        "pending",
    ]
    bucket_counts = {b: 0 for b in bucket_order}
    for n in nodes:
        bucket_counts[n["trust_bucket"]] += 1

    return {
        "paper": {
            "title": dag.get("title", ""),
            "author": "Sebastian van Strien",
            "version": meta.get("paper_version") or dag.get("version", ""),
            "source_file": Path(dag.get("source", "")).name or "thurston-v22-final.tex",
            "visibility": meta.get("visibility", "private"),
            "arxiv_url": meta.get("arxiv_url", "").strip(),
            "lean_repo_url": lean_browse_url,
            "overlay_note": meta.get("note", ""),
        },
        "stats": {
            "node_count": len(nodes),
            "edge_count": sum(len(n["dep_nodes"]) for n in nodes),
            "section_count": len(sections),
            "citation_count": len(citations),
            "bucket_counts": bucket_counts,
        },
        "sections": sections,
        "nodes": nodes,
        "citations": citations,
    }


def write_jsonl_exports(payload: dict[str, Any], out_dir: Path) -> None:
    """Write clean tabular nodes.jsonl and citations.jsonl for HF Dataset Viewer."""
    nodes_path = out_dir / "nodes.jsonl"
    with nodes_path.open("w", encoding="utf-8") as f:
        for n in payload["nodes"]:
            row = {
                "id": n["id"],
                "label": n["label"],
                "env": n["env"],
                "title": n["title"],
                "section_num": n["section_num"],
                "section_title": n["section_title"],
                "start_line": n["start_line"],
                "end_line": n["end_line"],
                "has_proof": n["has_proof"],
                "trust_bucket": n["trust_bucket"],
                "lean_status": n["lean_status"],
                "lean_files": [lf["path"] for lf in n["lean_files"]],
                "lean_declarations": [lf["decl"] for lf in n["lean_files"]],
                "lean_urls": [lf["url"] for lf in n["lean_files"]],
                "audit_verdict": n["audit"]["verdict"],
                "audit_models": n["audit"]["models"],
                "audit_summary": n["audit"]["summary"],
                "confirmed_issues": n["audit"]["confirmed_issues"],
                "dep_nodes": n["dep_nodes"],
                "dependents": n["dependents"],
                "cited_keys": sorted({c["key"] for c in n["cites"]}),
                "statement_tex": n["statement_tex"],
            }
            f.write(json.dumps(row, ensure_ascii=False) + "\n")

    cites_path = out_dir / "citations.jsonl"
    with cites_path.open("w", encoding="utf-8") as f:
        for c in payload["citations"]:
            row = {
                "key": c["key"],
                "tag": c["tag"],
                "year": c["year"],
                "maturity": c["maturity"],
                "maturity_inferred": c["maturity_inferred"],
                "checked": c["checked"],
                "note": c["note"],
                "primary_url": c["primary_url"],
                "cited_by_nodes": [x["node_id"] for x in c["cited_by"]],
                "cited_by_labels": [x["label"] for x in c["cited_by"]],
                "reference_text": c["plain"],
            }
            f.write(json.dumps(row, ensure_ascii=False) + "\n")


def write_space_readme(payload: dict[str, Any], out_dir: Path) -> None:
    """Write HF Static Space README.md with valid YAML frontmatter."""
    st = payload["stats"]
    bc = st["bucket_counts"]
    p = payload["paper"]
    is_private = p.get("visibility", "private") != "public"
    heading_suffix = " (Private Preview)" if is_private else ""
    if is_private:
        banner = (
            f"> **Private preview:** Built from unpublished draft `{p['source_file']}`. "
            "Keep this Space private while reviewing."
        )
        mirror_adj = "private mirror"
    else:
        paper_url = p.get("arxiv_url", "")
        if paper_url:
            paper_label = (
                "Hexagon"
                if "hexagonmath.org" in paper_url
                else "arXiv"
                if "arxiv.org" in paper_url
                else "paper"
            )
            arxiv_link = f" ([{paper_label}]({paper_url}))"
        else:
            arxiv_link = ""
        banner = f"Interactive verification map accompanying the paper{arxiv_link}."
        mirror_adj = "companion Lean 4"
    readme = f"""---
title: Proof Verification Map — Thurston Algorithm
emoji: 📐
colorFrom: green
colorTo: gray
sdk: static
app_file: index.html
pinned: false
short_description: "Proof map for Lean 4 proofs, AI audits, and citations"
---

# Proof Verification Map — Complex Thurston Algorithm{heading_suffix}

Interactive verification map for **{p["title"]}** ({p["version"]}).

{banner}

## What this shows

- **{st["node_count"]} results** across {st["section_count"]} sections ({st["edge_count"]} internal proof links)
- **{st["citation_count"]} references** graded by publication age and verification status
- **Verification breakdown (v22 — all 22 referee items from v21 resolved):**
  - Machine-checked (Lean 4 + Mathlib): **{bc["proved_lean"]}**
  - Partial Lean / from stated assumptions: **{bc["lean_interface"]}**
  - AI-reviewed solid (not Lean-checked): **{bc["audited_solid"]}**

## Views

1. **Proof Outline:** Section-by-section index with a slide-over reading drawer and clickable proof connections.
2. **Dependency Graph:** Top-to-bottom layered proof graph ordered by logical proof flow (§2 → §4 → §5 → §6 → §7 → §9 → Main Theorems A–E → Applications §11–12), with transitive reduction of unfocused shortcuts, natural vertical scrolling, quick-jump search, interactive neighbor dock, and trace presets for Theorems A–B, Theorem C, Theorem D, Epstein finite-type, and Lean-backed chains.
3. **References:** All {st["citation_count"]} citations with age/venue grades, check status, direct arXiv/DOI/PDF links, and reverse links to results.
4. **Lean 4 Proofs:** Direct links to concept-named `.lean` files in the {mirror_adj} repository.
"""
    (out_dir / "README.md").write_text(readme, encoding="utf-8")


def build_space(dag_path: Path, overlay_path: Path, out_dir: Path, template_path: Path) -> dict[str, Any]:
    dag = json.loads(dag_path.read_text(encoding="utf-8"))
    overlay = json.loads(overlay_path.read_text(encoding="utf-8"))
    payload = build_merged_payload(dag, overlay)

    out_dir.mkdir(parents=True, exist_ok=True)
    embedded_json = safe_json_for_script(payload)
    html_template = template_path.read_text(encoding="utf-8")
    html = html_template.replace("__NAVIGATOR_DATA__", embedded_json)
    (out_dir / "index.html").write_text(html, encoding="utf-8")

    write_space_readme(payload, out_dir)
    write_jsonl_exports(payload, out_dir)
    return payload


def main() -> None:
    repo_root = Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description="Build the static HF Space proof verification map.")
    parser.add_argument("--dag", type=Path, default=repo_root / "ledger/v22_dag.json")
    parser.add_argument("--overlay", type=Path, default=repo_root / "ledger/audit_overlay_v22.json")
    parser.add_argument("--template", type=Path, default=repo_root / "tools/space/template.html")
    parser.add_argument("--out-dir", type=Path, default=repo_root / "_site/space")
    args = parser.parse_args()

    payload = build_space(args.dag, args.overlay, args.out_dir, args.template)
    st = payload["stats"]
    print(
        f"Built {args.out_dir / 'index.html'} "
        f"({st['node_count']} results, {st['edge_count']} links, {st['citation_count']} refs)"
    )
    print(f"Trust breakdown: {st['bucket_counts']}")


if __name__ == "__main__":
    main()

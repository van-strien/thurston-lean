#!/usr/bin/env python3
"""Deterministic TeX -> true-dependency DAG extractor for thurston-v22-final.tex."""
from __future__ import annotations

import argparse
import json
import pathlib
import re

ENVS = (
    "theorem",
    "prop",
    "lemma",
    "corollary",
    "definition",
    "remark",
    "pushforwardlemma",
    "matrixlemma",
    "analyticprep",
    "thmA",
    "thmB",
    "thmC",
    "thmD",
    "thmE",
)
ENV_PAT = "|".join(ENVS)
MAIN_THM_ENVS = {"thmA", "thmB", "thmC", "thmD", "thmE"}


def line_of(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def slice_lines(lines: list[str], start_line: int, end_line: int) -> str:
    """1-indexed inclusive line slice."""
    return "\n".join(lines[start_line - 1 : end_line]).strip()


def strip_figures(s: str) -> str:
    return re.sub(r"\\begin\{figure\}.*?\\end\{figure\}", "", s, flags=re.DOTALL).strip()


def extract_cites(s: str) -> list[dict]:
    out = []
    for m in re.finditer(r"\\cite(?:\[([^\]]*)\])?\{([^}]+)\}", s):
        pin = (m.group(1) or "").strip()
        for key in m.group(2).split(","):
            key = key.strip()
            if key:
                out.append({"key": key, "pinpoint": pin})
    if r"\mpr" in s:
        out.append({"key": "MPR", "pinpoint": ""})
    return out


def extract_refs(s: str) -> list[str]:
    refs = []
    for m in re.finditer(r"\\(?:eq)?ref\{([^}]+)\}", s):
        r = m.group(1).strip()
        if r not in refs:
            refs.append(r)
    return refs


def merge_unique(seq: list[str], extra: list[str], exclude: set[str] | None = None) -> list[str]:
    excl = exclude or set()
    out = [x for x in seq if x not in excl]
    for x in extra:
        if x not in excl and x not in out:
            out.append(x)
    return out


def merge_cites(base: list[dict], extra: list[dict]) -> list[dict]:
    seen = {(c["key"], c["pinpoint"]) for c in base}
    out = list(base)
    for c in extra:
        pair = (c["key"], c["pinpoint"])
        if pair not in seen:
            seen.add(pair)
            out.append(c)
    return out


def parse_bib(text: str) -> dict[str, dict]:
    bib = {}
    m_start = re.search(r"\\begin\{thebibliography\}", text)
    if not m_start:
        return bib
    bib_text = text[m_start.start() :]
    entries = list(re.finditer(r"\\bibitem(?:\[([^\]]*)\])?\{([^}]+)\}", bib_text))
    for i, em in enumerate(entries):
        tag = (em.group(1) or em.group(2)).strip()
        key = em.group(2).strip()
        st = em.end()
        en = (
            entries[i + 1].start()
            if i + 1 < len(entries)
            else bib_text.find(r"\end{thebibliography}")
        )
        raw = re.sub(r"\s+", " ", bib_text[st:en]).strip()
        urls = re.findall(r"\\href\{([^}]+)\}", raw)
        bib[key] = {"tag": tag, "raw": raw, "urls": urls}
    return bib


def check_dag_acyclic(nodes: list[dict]) -> None:
    adj = {n["id"]: n["dep_nodes"] for n in nodes}
    color = {nid: 0 for nid in adj}

    def dfs(u: str, path: list[str]) -> None:
        color[u] = 1
        for v in adj[u]:
            if v == u:
                raise RuntimeError(f"Self-loop detected on {u}")
            if v not in color:
                continue
            if color[v] == 1:
                raise RuntimeError(f"Cycle detected: {' -> '.join(path + [v])}")
            if color[v] == 0:
                dfs(v, path + [v])
        color[u] = 2

    for nid in adj:
        if color[nid] == 0:
            dfs(nid, [nid])


def main() -> None:
    repo_root = pathlib.Path(__file__).resolve().parents[2]
    parser = argparse.ArgumentParser(description="Extract v22 dependency DAG JSON from a .tex manuscript.")
    parser.add_argument("--tex", type=pathlib.Path, required=True, help="Path to v22 .tex manuscript")
    parser.add_argument(
        "--out",
        type=pathlib.Path,
        default=repo_root / "ledger/v22_dag.json",
        help="Output JSON path (default: ledger/v22_dag.json)",
    )
    args = parser.parse_args()
    tex_path: pathlib.Path = args.tex
    out_path: pathlib.Path = args.out
    out_path.parent.mkdir(parents=True, exist_ok=True)

    text = tex_path.read_text(encoding="utf-8")
    lines = text.splitlines()

    # Track sections
    sections = []
    sec_num = 0
    for m in re.finditer(r"\\section(\*)?\{([^}]+)\}(?:\\label\{([^}]+)\})?", text):
        starred = bool(m.group(1))
        if not starred:
            sec_num += 1
        sections.append(
            {
                "num": None if starred else sec_num,
                "title": m.group(2).strip(),
                "label": m.group(3) or "",
                "pos": m.start(),
                "line": line_of(text, m.start()),
            }
        )

    def section_for(pos: int) -> dict:
        cur = {"num": 0, "title": "Preamble/Abstract", "label": ""}
        for s in sections:
            if s["pos"] <= pos:
                cur = s
            else:
                break
        return cur

    # Extract all theorem-like blocks and optional immediately following proofs
    # (allow an intervening \end{samepage} such as around Theorem l:record)
    block_re = re.compile(
        rf"\\begin\{{({ENV_PAT})\}}(?:\[([^\]]*)\])?(.*?)\\end\{{\1\}}",
        re.DOTALL,
    )
    proof_re = re.compile(
        r"^\s*(?:\\end\{samepage\}\s*)?(?:%[^\n]*\n\s*)*\\begin\{proof\}(?:\[([^\]]*)\])?(.*?)\\end\{proof\}",
        re.DOTALL,
    )

    nodes = []
    seen_ids = set()
    for idx, m in enumerate(block_re.finditer(text)):
        env = m.group(1)
        opt_title = (m.group(2) or "").strip()
        body = m.group(3)
        lbl_m = re.search(r"\\label\{([^}]+)\}", body)
        if lbl_m:
            label = lbl_m.group(1).strip()
        elif env in MAIN_THM_ENVS:
            label = env
        else:
            label = f"{env}_L{line_of(text, m.start())}"
        if label in seen_ids:
            label = f"{label}_{idx}"
        seen_ids.add(label)

        tail = text[m.end() :]
        pm = proof_re.match(tail)
        proof_text = ""
        proof_title = ""
        end_pos = m.end()
        if pm:
            proof_title = (pm.group(1) or "").strip()
            proof_text = pm.group(2).strip()
            end_pos = m.end() + pm.end()

        sec = section_for(m.start())
        full_tex = text[m.start() : end_pos]
        refs = [r for r in extract_refs(full_tex) if r != label]
        cites = extract_cites(full_tex)

        nodes.append(
            {
                "id": label,
                "env": env,
                "title": opt_title,
                "section_num": sec["num"],
                "section_title": sec["title"],
                "section_label": sec["label"],
                "start_line": line_of(text, m.start()),
                "end_line": line_of(text, end_pos),
                "has_proof": bool(proof_text),
                "statement_tex": m.group(0).strip(),
                "proof_title": proof_title,
                "proof_tex": proof_text,
                "refs": refs,
                "cites": cites,
            }
        )

    node_by_id = {n["id"]: n for n in nodes}

    # --- Attach separated / prose proofs with exact v22 line ranges ---

    # 1. Theorem 12.8 (thm:ep-final):
    #    Prose proof (L1988-2063) + \begin{proof}[Completion of the sufficiency proof] (L2116-2218),
    #    separated by Lemma lem:ep-mixed (L2065-2114).
    #    Note: L2005-2010 is an illustrative remark pointing back to thm:ep-boundary, not a proof dependency.
    ep_node = node_by_id["thm:ep-final"]
    ep_prose_part1 = slice_lines(lines, 1988, 2003)
    ep_remark_interlude = slice_lines(lines, 2005, 2010)
    ep_prose_part2 = slice_lines(lines, 2012, 2063)
    ep_completion_raw = slice_lines(lines, 2116, 2218)
    ep_completion_inner = re.sub(
        r"^\\begin\{proof\}(?:\[[^\]]*\])?\s*|\s*\\end\{proof\}$",
        "",
        ep_completion_raw,
        flags=re.DOTALL,
    ).strip()
    ep_node["proof_title"] = "Sections 12.2 prose (L1988–2063) & Completion of the sufficiency proof (L2116–2218)"
    ep_node["proof_tex"] = (
        ep_prose_part1
        + "\n\n"
        + ep_remark_interlude
        + "\n\n"
        + ep_prose_part2
        + "\n\n\\textbf{Completion of the sufficiency proof (after Lemma~\\ref{lem:ep-mixed}).}\n\n"
        + ep_completion_inner
    )
    ep_node["has_proof"] = True
    ep_dep_source = "\n".join([ep_prose_part1, ep_prose_part2, ep_completion_inner])
    ep_node["refs"] = merge_unique(ep_node["refs"], extract_refs(ep_dep_source), exclude={"thm:ep-final"})
    ep_node["cites"] = merge_cites(ep_node["cites"], extract_cites(ep_dep_source))

    # 2. Main Theorem A (entire Levy criterion):
    #    Existence for transcendental maps: Section 8 (L1496-1532, using §7 setup l:record, l:transport, l:components)
    #    Existence for polynomials + necessity: Section 9 (L1564, L1576)
    sec8_prose = strip_figures(slice_lines(lines, 1497, 1531))
    sec9_exist = slice_lines(lines, 1564, 1564)
    sec9_conv = slice_lines(lines, 1566, 1574)
    sec9_nec = slice_lines(lines, 1576, 1576)
    sec9_uniq = slice_lines(lines, 1578, 1578)

    thmA = node_by_id["thmA"]
    thmA["proof_title"] = "Sections 8 & 9 (L1496–1532, L1564–1576)"
    thmA["proof_tex"] = (
        "\\textbf{Existence (Section~\\ref{sec:persistence}, L1496–1532).}\n\n"
        + sec8_prose
        + "\n\n\\textbf{Polynomial existence & necessity (Section~\\ref{sec:necessity}, L1564, L1576).}\n\n"
        + sec9_exist
        + "\n\n"
        + sec9_nec
    )
    thmA["has_proof"] = True
    thmA_refs = extract_refs(sec8_prose + "\n" + sec9_exist + "\n" + sec9_nec)
    # Section 8 operates under the setup of §7 (Theorem l:record, Proposition l:transport, Lemma l:components)
    # and necessity uses convergence via Lemma l:pushforward (L1566-1574).
    thmA_extra = ["l:pushforward", "l:record", "l:transport", "l:components"]
    thmA["refs"] = merge_unique(thmA["refs"], thmA_refs + thmA_extra, exclude={"thmA"})
    thmA["cites"] = merge_cites(thmA["cites"], extract_cites(sec9_exist + "\n" + sec9_nec))

    # 3. Main Theorem B (uniqueness and convergence for entire maps):
    #    Section 9 (L1566-1578)
    thmB = node_by_id["thmB"]
    thmB["proof_title"] = "Section 9 (L1566–1578)"
    thmB["proof_tex"] = sec9_conv + "\n\n" + sec9_uniq
    thmB["has_proof"] = True
    thmB["refs"] = merge_unique(thmB["refs"], extract_refs(thmB["proof_tex"]), exclude={"thmB"})
    thmB["cites"] = merge_cites(thmB["cites"], extract_cites(thmB["proof_tex"]))

    # 4. Main Theorem C (meromorphic maps, s>=2):
    #    Section 8.1 (L1533-1535) + Section 9.1 (L1590-1592), meromorphic branch
    sec81_prose = slice_lines(lines, 1534, 1534)
    sec91_prose = slice_lines(lines, 1591, 1591)

    thmC = node_by_id["thmC"]
    thmC["proof_title"] = "Sections 8.1 & 9.1 (L1533–1535, L1590–1592)"
    thmC["proof_tex"] = (
        "\\textbf{Existence (Section~\\ref{sec:existence-merrat}, L1534).}\n\n"
        + sec81_prose
        + "\n\n\\textbf{Necessity, convergence & uniqueness (Section~\\ref{sec:necessity-obstruction}, L1591).}\n\n"
        + sec91_prose
    )
    thmC["has_proof"] = True
    thmC_deps = [
        "l:pushforward-gen",
        "l:record",
        "l:transport",
        "p:vertical-gen",
        "lem:levy-obstruction",
        "l:components",
        "l:cylinder-mass",
        "p:necessity-obstruction",
    ]
    thmC["refs"] = merge_unique(thmC["refs"], thmC_deps, exclude={"thmC"})

    # 5. Main Theorem D (branched coverings with hyperbolic orbifold):
    #    Section 8.1 (L1533-1535) + Section 9.1 (L1590-1592), rational branch
    thmD = node_by_id["thmD"]
    thmD["proof_title"] = "Sections 8.1 & 9.1 (L1533–1535, L1590–1592)"
    thmD["proof_tex"] = (
        "\\textbf{Existence (Section~\\ref{sec:existence-merrat}, L1534).}\n\n"
        + sec81_prose
        + "\n\n\\textbf{Necessity, convergence & uniqueness (Section~\\ref{sec:necessity-obstruction}, L1591).}\n\n"
        + sec91_prose
    )
    thmD["has_proof"] = True
    thmD_deps = [
        "l:pushforward-gen",
        "lem:saturation",
        "prop:reduction",
        "l:record",
        "l:transport",
        "p:vertical-gen",
        "lem:levy-obstruction",
        "thm:rat-components",
        "l:cylinder-mass",
        "p:necessity-obstruction",
    ]
    thmD["refs"] = merge_unique(thmD["refs"], thmD_deps, exclude={"thmD"})

    # 6. Main Theorem E (obstruction without a Levy cycle):
    #    Section 10 (L1598-1615); L1614 invokes Theorem C and Proposition p:necessity-obstruction
    sec10_prose = slice_lines(lines, 1599, 1614)
    thmE = node_by_id["thmE"]
    thmE["proof_title"] = "Section 10 (L1598–1615)"
    thmE["proof_tex"] = sec10_prose
    thmE["has_proof"] = True
    thmE["refs"] = merge_unique(
        thmE["refs"],
        extract_refs(sec10_prose) + ["thmC"],
        exclude={"thmE"},
    )
    thmE["cites"] = merge_cites(thmE["cites"], extract_cites(sec10_prose))

    # 7. Theorem 11.1 (pl): explicitly invokes Theorem A (L1684, L1712) and Theorem B (L1724) by text
    pl_node = node_by_id["pl"]
    pl_node["refs"] = merge_unique(pl_node["refs"], ["thmA", "thmB"], exclude={"pl"})

    # 8. Proposition 4.11 (l:cylinder-levy): L1037 invokes "the Matrix Lemma" (l:matrix) by text
    cyl_levy = node_by_id["l:cylinder-levy"]
    cyl_levy["refs"] = merge_unique(cyl_levy["refs"], ["l:matrix"], exclude={"l:cylinder-levy"})

    # Link internal edges between extracted node IDs (strictly excluding self-loops)
    node_ids = {n["id"] for n in nodes}
    for n in nodes:
        n["dep_nodes"] = [r for r in n["refs"] if r in node_ids and r != n["id"]]
        n["other_refs"] = [r for r in n["refs"] if r not in node_ids]

    check_dag_acyclic(nodes)

    bib = parse_bib(text)
    dag = {
        "source": tex_path.name,
        "title": "Entire, meromorphic and rational Thurston maps: existence and uniqueness of realizations",
        "version": "v22 (3 December 2026)",
        "sections": [{k: v for k, v in s.items() if k != "pos"} for s in sections],
        "bibliography": bib,
        "nodes": nodes,
    }
    out_path.write_text(json.dumps(dag, indent=2, ensure_ascii=False), encoding="utf-8")

    total_edges = sum(len(n["dep_nodes"]) for n in nodes)
    print(f"Wrote {out_path}: {len(sections)} sections, {len(nodes)} nodes, {total_edges} edges, {len(bib)} bib entries")
    print("\n=== Key Main & Application Nodes ===")
    for key in ["thmA", "thmB", "thmC", "thmD", "thmE", "pl", "l:record", "l:cylinder-levy", "thm:ep-final"]:
        n = node_by_id[key]
        print(f"  {key:16s} proof={str(n['has_proof']):5s} ({len(n['dep_nodes']):2d} deps): {n['dep_nodes']}")


if __name__ == "__main__":
    main()

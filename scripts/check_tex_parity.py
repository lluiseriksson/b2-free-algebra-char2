"""Verify exact parity between paper/main.tex tables, results JSONs, and Lean axiom audit."""

from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "main.tex"
VERIFY_JSON = ROOT / "results" / "verify_summary.json"
AXIOM_LOG = ROOT / "results" / "axiom_audit.log"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_axiom_log() -> list[str]:
    if not AXIOM_LOG.exists():
        return []
    text = AXIOM_LOG.read_text(encoding="utf-8")
    decls = []
    for line in text.splitlines():
        m = re.match(r"^'([^']+)' does not depend on any axioms$", line.strip())
        if m:
            decls.append(m.group(1))
            continue
        m2 = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m2:
            decls.append(m2.group(1))
            axs = {a.strip() for a in m2.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            assert not bad, f"Disallowed axioms in {m2.group(1)}: {bad}"
    return decls


def check_tex_parity() -> None:
    tex = TEX_PATH.read_text(encoding="utf-8")
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "Lluis Eriksson" in tex, "Author name mismatch"
    assert "Lluís" not in tex, "Unexpected accented name"

    # Zero forbidden dashes in prose (ignore comments and LaTeX negative signs/ranges inside math)
    for idx, line in enumerate(tex.splitlines(), 1):
        code = line.split("%", 1)[0]
        assert "—" not in code, f"Em-dash on line {idx}"
        assert "–" not in code, f"En-dash on line {idx}"
        if "--" in code:
            raise AssertionError(f"Double-hyphen '--' on line {idx}: {code}")

    # Parse Table 1 (exact F_2 dimensions) and match verify_summary.json
    data = json.loads(VERIFY_JSON.read_text(encoding="utf-8"))
    by_m = {tuple(r["m"]): r for r in data["exact_b2_dims_f2"]}
    m_table = re.search(r"\\label\{tab:dims\}(.*?)\\end\{table\}", tex, re.S)
    assert m_table, "Missing tab:dims"
    # Extract rows: $(m)$ & $N$ & $|O|$ & $\dim L_2$ & $\operatorname{rank} L_3$ & $\dim B_2$ & target \\
    row_pat = re.compile(
        r"\$\(([0-9,]+)\)\$\s*&\s*\$([0-9,]+)\$\s*&\s*\$([0-9,]+)\$\s*&\s*\$([0-9,]+)\$\s*&\s*\$([0-9,]+)\$\s*&\s*\$([0-9,]+)\$\s*&\s*\$([0-9,]+)\$"
    )
    rows = row_pat.findall(m_table.group(1))
    assert len(rows) == len(by_m), f"Table rows {len(rows)} != JSON rows {len(by_m)}"
    for ms, ns, os_, l2s, l3s, b2s, exps in rows:
        m_tup = tuple(int(x) for x in ms.split(","))
        rec = by_m[m_tup]
        assert int(ns.replace(",", "")) == rec["words"], f"words mismatch for {m_tup}"
        assert int(os_.replace(",", "")) == rec["orbits"], f"orbits mismatch for {m_tup}"
        assert int(l2s.replace(",", "")) == rec["dim_l2"], f"dim_l2 mismatch for {m_tup}"
        assert int(l3s.replace(",", "")) == rec["rank_l3"], f"rank_l3 mismatch for {m_tup}"
        assert int(b2s.replace(",", "")) == rec["dim_b2"], f"dim_b2 mismatch for {m_tup}"
        assert int(exps.replace(",", "")) == rec["expected"], f"expected mismatch for {m_tup}"

    # Check Lean axiom log declaration count parity if present
    decls = check_axiom_log()
    if decls:
        lean_table = re.search(r"\\label\{tab:lean\}(.*?)\\end\{table\}", tex, re.S)
        assert lean_table, "Missing tab:lean"
        for d in decls:
            short = d.split(".", 1)[-1]
            # Escape underscores for LaTeX \texttt matching
            esc = short.replace("_", r"\_")
            assert esc in lean_table.group(1), f"Lean decl {short} missing from tab:lean"
        assert str(len(decls)) in tex, f"Lean decl count {len(decls)} missing from main.tex"
        print(f"TEX_PARITY_OK rows={len(rows)} lean_decls={len(decls)}")
    else:
        print(f"TEX_PARITY_OK rows={len(rows)} lean_decls=skipped")


if __name__ == "__main__":
    check_tex_parity()

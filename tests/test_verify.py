#!/usr/bin/env python3
"""Comprehensive regression and integrity test suite for Cycle #25 (ARR-2026-7QXF52VMVG9TN8XC)."""
import json
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC_VF = ROOT / "src" / "verify_zero_float.py"
CERTS = ROOT / "certificates" / "projective_certs.json"
REPORT = ROOT / "results" / "zero_float_report.json"
LEAN = ROOT / "lean" / "ProjectiveSpectralRPBounds.lean"
TEX = ROOT / "paper" / "paper.tex"


def test_zero_float_ast_and_24_benchmarks():
    """Run AST-audited stdlib-only exact-Q verifier and confirm all 24 benchmarks pass."""
    res = subprocess.run([sys.executable, str(SRC_VF)], capture_output=True, text=True, check=True)
    assert "ALL 24/24 ZERO-FLOAT EXACT-Q BENCHMARKS CERTIFIED PASS" in res.stdout
    rep = json.loads(REPORT.read_text(encoding="utf-8"))
    assert rep["ast_audit_pass"] is True
    assert rep["all_pass"] is True
    assert rep["count"] == 24
    assert all(b["pass"] is True for b in rep["benchmarks"])


def test_watson_and_dobrushin_enclosures():
    """Confirm certified exact-Q Watson integrals I_3, I_4, I_5 and Dobrushin lower bounds."""
    rep = json.loads(REPORT.read_text(encoding="utf-8"))
    w = rep["watson_enclosures"]
    assert Fraction("0.505462019717326") < Fraction(w["3"]["lo_rat"]) < Fraction(w["3"]["hi_rat"]) < Fraction("0.505462019717327")
    assert Fraction(w["4"]["lo_rat"]) < Fraction("0.3098667805") < Fraction(w["4"]["hi_rat"])
    assert Fraction(w["5"]["lo_rat"]) < Fraction("0.2312615808") < Fraction(w["5"]["hi_rat"])
    dob = rep["dobrushin_lower_bounds"]
    assert dob["3"]["lo_dec"] == "0.336472"
    assert dob["4"]["lo_dec"] == "0.251314"
    assert dob["5"]["lo_dec"] == "0.200670"


def test_lean_source_hygiene():
    """Verify Lean 4.36.0 file has zero imports, zero sorry, zero native_decide, and all 12 theorems."""
    txt = LEAN.read_text(encoding="utf-8")
    code_only = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert not re.search(r"^\s*import\s+", code_only, re.M), "Lean file must have zero imports (pure Init)"
    assert not re.search(r"\bsorry\b", code_only), "Lean file contains sorry"
    assert not re.search(r"\bnative_decide\b", code_only), "Lean file contains native_decide"
    thms = re.findall(r"^theorem\s+(\w+)", txt, re.M)
    assert len(thms) == 12, f"Expected 12 theorems, found {len(thms)}: {thms}"


def test_lean_table_matches_json_certificates():
    """Verify all 24 benchmark tuples in Lean Theorem 10 match results/zero_float_report.json identically."""
    rep = json.loads(REPORT.read_text(encoding="utf-8"))
    txt = LEAN.read_text(encoding="utf-8")
    tuples = re.findall(
        r"\(\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+),\s*(\d+)\s*\)",
        txt,
    )
    assert len(tuples) == 24, f"Expected 24 Lean tuples, found {len(tuples)}"
    dob_map = rep["dobrushin_lower_bounds"]
    for rec, tup in zip(rep["benchmarks"], tuples):
        d, an, ad, N, bn, bd, fn, fd, dob = [int(x) for x in tup]
        assert d == rec["d"], f"d mismatch for {rec['key']}"
        assert Fraction(an, ad) == Fraction(rec["alpha"]), f"alpha mismatch for {rec['key']}"
        assert N == rec["N"], f"N mismatch for {rec['key']}"
        assert Fraction(bn, bd) == Fraction(rec["beta_cert"]), f"beta_cert mismatch for {rec['key']}"
        assert Fraction(fn, fd) == Fraction(rec["beta_fss_lo_dec"]), f"fss_lo mismatch for {rec['key']}"
        assert Fraction(dob, 1000000) == Fraction(dob_map[str(d)]["lo_dec"]), f"dob mismatch for {rec['key']}"
        assert rec["halfline_subintervals"] >= 1, f"Missing half-line interval cert for {rec['key']}"


def test_figures_present():
    """Ensure all 4 PDF+PNG publication figures exist and are non-empty."""
    stems = [
        "fig1_spectral_multiplier_goldstone",
        "fig2_breaking_n2_barrier",
        "fig3_lebwohl_lasher_and_high_d",
        "fig4_physical_kernel_phase_transition",
    ]
    for st in stems:
        for ext in [".pdf", ".png"]:
            p = ROOT / "paper" / "figures" / f"{st}{ext}"
            assert p.exists() and p.stat().st_size > 10000, f"Missing or tiny figure: {p}"


def test_latex_table_matches_json_certificates():
    """Verify every single row of Table 1 in paper/paper.tex matches results/zero_float_report.json
    with strict outward rounding and exact rational fractions."""
    rep = json.loads(REPORT.read_text(encoding="utf-8"))
    tex = TEX.read_text(encoding="utf-8")
    # Locate Table 1 block between % BEGIN_CERT_TABLE and % END_CERT_TABLE
    m = re.search(r"% BEGIN_CERT_TABLE(.*?)% END_CERT_TABLE", tex, re.S)
    assert m is not None, "Missing % BEGIN_CERT_TABLE ... % END_CERT_TABLE markers in paper.tex"
    block = m.group(1)
    rows = [ln.strip() for ln in block.splitlines() if "&" in ln and r"\\" in ln and not ln.strip().startswith("%")]
    assert len(rows) == 24, f"Expected 24 rows in Table 1, found {len(rows)}"
    for rec, ln in zip(rep["benchmarks"], rows):
        cols = [c.strip() for c in ln.split(r"\\")[0].split("&")]
        # Expected columns:
        # 0: Model, 1: d, 2: beta_cert (frac), 3: beta_cert (dec), 4: beta_FSS (>=), 5: ratio (<=),
        # 6: M_cut, 7: Lam_0 (<=), 8: U_tail (<=), 9: S_target (>=)
        assert len(cols) == 10, f"Expected 10 columns for {rec['key']}, got {len(cols)}: {cols}"
        assert cols[1] == str(rec["d"]), f"d mismatch for {rec['key']}"
        assert cols[2].replace("$", "").strip() == rec["beta_cert"], f"frac mismatch for {rec['key']}: {cols[2]} vs {rec['beta_cert']}"
        assert cols[3] == rec["beta_cert_dec"], f"dec mismatch for {rec['key']}: {cols[3]} vs {rec['beta_cert_dec']}"
        assert cols[4] == rec["beta_fss_lo_dec"], f"FSS mismatch for {rec['key']}: {cols[4]} vs {rec['beta_fss_lo_dec']}"
        assert cols[5] == rec["ratio_hi_dec"], f"ratio mismatch for {rec['key']}: {cols[5]} vs {rec['ratio_hi_dec']}"
        assert cols[6] == str(rec["M_cut"]), f"M_cut mismatch for {rec['key']}"
        assert cols[7] == rec["lam0_hi_dec"], f"Lam0 mismatch for {rec['key']}"
        assert cols[8] == rec["u_tail_dec"], f"U_tail mismatch for {rec['key']}"
        assert cols[9] == rec["S_target_dec"], f"S_target mismatch for {rec['key']}"

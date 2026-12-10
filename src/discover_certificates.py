#!/usr/bin/env python3
"""Discover sharp exact rational critical-point upper bounds for 24 benchmark FP^{N-1} models.

All bounds are later independently certified with zero floating-point arithmetic by
src/verify_zero_float.py.
"""
import json
import math
from fractions import Fraction
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50

WATSON = {
    3: mp.mpf("0.50546201971732600605"),
    4: mp.mpf("0.30986678046284890980"),
    5: mp.mpf("0.23126158080054710820"),
}

BENCHMARKS = [
    # 3D RP^{N-1} (alpha = 1/2)
    ("3D_RP2_LL",  "RP", "1/2", 3,  3,  10000),
    ("3D_RP3",     "RP", "1/2", 4,  3,  10000),
    ("3D_RP4",     "RP", "1/2", 5,  3,  10000),
    ("3D_RP9",     "RP", "1/2", 10, 3,  10000),
    ("3D_RP19",    "RP", "1/2", 20, 3,  1000),
    ("3D_RP39",    "RP", "1/2", 40, 3,  1000),
    # 3D CP^{N-1} (alpha = 1)
    ("3D_CP2",     "CP", "1",   3,  3,  10000),
    ("3D_CP3",     "CP", "1",   4,  3,  10000),
    ("3D_CP4",     "CP", "1",   5,  3,  10000),
    ("3D_CP9",     "CP", "1",   10, 3,  10000),
    ("3D_CP19",    "CP", "1",   20, 3,  1000),
    ("3D_CP39",    "CP", "1",   40, 3,  1000),
    # 3D HP^{N-1} (alpha = 2)
    ("3D_HP2",     "HP", "2",   3,  3,  10000),
    ("3D_HP4",     "HP", "2",   5,  3,  10000),
    ("3D_HP9",     "HP", "2",   10, 3,  1000),
    ("3D_HP19",    "HP", "2",   20, 3,  1000),
    # 4D (d = 4)
    ("4D_RP2",     "RP", "1/2", 3,  4,  10000),
    ("4D_RP9",     "RP", "1/2", 10, 4,  10000),
    ("4D_RP39",    "RP", "1/2", 40, 4,  1000),
    ("4D_CP2",     "CP", "1",   3,  4,  10000),
    ("4D_CP9",     "CP", "1",   10, 4,  10000),
    ("4D_HP2",     "HP", "2",   3,  4,  10000),
    # 5D (d = 5)
    ("5D_RP2",     "RP", "1/2", 3,  5,  10000),
    ("5D_CP2",     "CP", "1",   3,  5,  10000),
]


def r1_val(al, N, beta):
    a = mp.mpf(al.numerator) / al.denominator
    b = a * N
    c0 = mp.hyp1f1(a, b, beta)
    c1 = beta * a / (b * (b + 1)) * mp.hyp1f1(a + 1, b + 2, beta)
    return c1 / c0


def U_mon(a, b, beta, m):
    """Strictly decreasing closed-form analytic tail bound on Lambda_m(beta) for N >= 3."""
    if m < 1:
        return mp.mpf("1e9")
    D_m = (b + 2*m - 1) / beta - (b - 2*a) / (b + 2*m - 2)
    D_m2 = (b + 2*m + 3) / beta - (b - 2*a) / (b + 2*m + 2)
    if D_m <= 0 or D_m2 <= 0:
        return mp.mpf("1e9")
    # 1/beta excess term (strictly decreasing in m):
    inv_b_term = (2*(b - a) + (b + 1 - 2*a) * ((b - a)*(b - 1)/((a + m)*(b + 2*m - 1)) + (2*b - 2*a - 1)/(b + 2*m - 1))) / beta
    # const_m upper bound (strictly decreasing in m):
    const_term = (b - 2*a) / (2 * (b + 2*m - 2))
    # G_m / p_{m+1} (strictly decreasing in m for N >= 3):
    G_over_p1 = (b - a + m) * (b + m - 1) / ((a + m) * (b + 2*m - 1))
    # r_ub terms (strictly decreasing in m):
    r_terms = G_over_p1 * (mp.mpf("0.5") / D_m2) + mp.mpf("0.25") / D_m
    return inv_b_term + const_term + r_terms


def main():
    certs = []
    for key, fam, al_str, N, d, denom in BENCHMARKS:
        al = Fraction(al_str)
        a = mp.mpf(al.numerator) / al.denominator
        b = a * N
        Id = WATSON[d]
        r_crit = Id / (1 + mp.sqrt(1 + Id**2))
        fss = float(mp.mpf(N) * (b + 1) * Id / 2)

        # Solve r_1(beta) = r_crit via bisection
        lo, hi = mp.mpf("0.05") * b, mp.mpf(fss)
        for _ in range(70):
            mid = (lo + hi) / 2
            if r1_val(al, N, mid) > r_crit:
                hi = mid
            else:
                lo = mid
        # Round UP to a clean rational with small safety margin (~2e-4 relative or 1/denom)
        num = int(math.ceil(float(hi) * denom)) + 1
        beta_rat = Fraction(num, denom)
        beta_mp = mp.mpf(beta_rat.numerator) / beta_rat.denominator
        target = 2 * (1 - mp.mpf(1) / N) / Id

        # Find smallest M_cut >= 1 where U_mon(M_cut) < target * (1 - 1e-4)
        M_cut = None
        for m in range(1, 2000):
            if U_mon(a, b, beta_mp, m) < target * mp.mpf("0.999"):
                M_cut = m
                break
        assert M_cut is not None, f"Could not find M_cut for {key}"

        # Compute exact Kummer series truncation K_terms so relative error < 1e-18 for all m <= M_cut
        # Ratio at k: ((m+a+k)*beta)/((2m+b+k)*(k+1)) <= beta / (k+1)
        K_terms = max(45, int(4.5 * float(beta_mp)) + 40)

        certs.append({
            "key": key,
            "family": fam,
            "alpha": al_str,
            "N": N,
            "d": d,
            "beta_cert": f"{beta_rat.numerator}/{beta_rat.denominator}",
            "beta_cert_dec": round(float(beta_rat), 6),
            "beta_exact_lam0": round(float(hi), 8),
            "beta_fss": round(fss, 8),
            "ratio_to_fss": round(float(beta_rat) / fss, 6),
            "M_cut": M_cut,
            "K_terms": K_terms,
        })
        print(f"{key:10s} | d={d} {fam}^{N-1:2d} | FSS={fss:9.4f} | cert={beta_rat.numerator}/{beta_rat.denominator} ({float(beta_rat):8.4f}) | ratio={float(beta_rat)/fss:.4f} | M_cut={M_cut:3d} K={K_terms:3d}")

    out_path = Path("/srv/work/pc-main/ym-discovery-cycle25/repo/certificates/projective_certs.json")
    out_path.write_text(json.dumps({"benchmarks": certs}, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {len(certs)} certificates to {out_path}")


if __name__ == "__main__":
    main()

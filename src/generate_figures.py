#!/usr/bin/env python3
"""Generate 4 publication-grade 300-DPI PDF+PNG figures for Cycle #25 (ARR-2026-7QXF52VMVG9TN8XC)."""
import json
import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import mpmath as mp

mp.mp.dps = 45

ROOT = Path(__file__).resolve().parent.parent
REPORT_PATH = ROOT / "results" / "zero_float_report.json"
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def cross_c(al, N, beta, m):
    a, b, bt = mp.mpf(al), mp.mpf(al) * N, mp.mpf(beta)
    return (bt**m) * mp.rf(a, m) / mp.rf(b, 2 * m) * mp.hyp1f1(m + a, 2 * m + b, bt)


def pq_AG(al, N, m):
    a, b = mp.mpf(al), mp.mpf(al) * N
    p = (m + a - 1) / (b + 2 * m - 2) if m >= 1 else mp.mpf(0)
    q = (b - a + m) / (b + 2 * m)
    A = m * p / (b + 2 * m - 1) if m >= 1 else mp.mpf(0)
    G = (b + m - 1) * q / (b + 2 * m - 1)
    return p, q, A, G


def lambda_seq(al, N, beta, M):
    c = [cross_c(al, N, beta, m) for m in range(M + 2)]
    out = []
    for m in range(M):
        _, _, A, G = pq_AG(al, N, m)
        rp = c[m + 1] / c[m]
        v = G * (1 / rp - rp)
        if m >= 1:
            rm = c[m] / c[m - 1]
            v -= A * (1 / rm - rm)
        out.append(float(v))
    return out


def U_mon_val(al, N, beta, m):
    a, b, bt = float(al), float(al) * N, float(beta)
    Dm = (b + 2 * m - 1) / bt - (b - 2 * a) / (b + 2 * m - 2)
    Dm2 = (b + 2 * m + 3) / bt - (b - 2 * a) / (b + 2 * m + 2)
    if Dm <= 0 or Dm2 <= 0:
        return float("nan")
    inv_b = (2 * (b - a) + (b + 1 - 2 * a) * ((b - a) * (b - 1) / ((a + m) * (b + 2 * m - 1)) + (2 * b - 2 * a - 1) / (b + 2 * m - 1))) / bt
    const_t = (b - 2 * a) / (2 * (b + 2 * m - 2))
    Gp1 = (b - a + m) * (b + m - 1) / ((a + m) * (b + 2 * m - 1))
    return inv_b + const_t + Gp1 * (0.5 / Dm2) + 0.25 / Dm


def eval_R_all(al, N, t, M):
    a = mp.mpf(al) * (N - 1) - 1
    b = mp.mpf(al) - 1
    y = 2 * mp.mpf(t) - 1
    P = [mp.mpf(0)] * (M + 1)
    P[0] = mp.mpf(1)
    if M >= 1:
        P[1] = mp.mpf("0.5") * (a - b + (a + b + 2) * y)
    for m in range(1, M):
        c1 = 2 * (m + 1) * (m + a + b + 1) * (2 * m + a + b)
        c2 = (2 * m + a + b + 1) * (a**2 - b**2)
        c3 = (2 * m + a + b) * (2 * m + a + b + 1) * (2 * m + a + b + 2)
        c4 = 2 * (m + a) * (m + b) * (2 * m + a + b + 2)
        P[m + 1] = ((c2 + c3 * y) * P[m] - c4 * P[m - 1]) / c1
    return [P[m] * mp.factorial(m) / mp.rf(a + 1, m) for m in range(M + 1)]


def cross_dim(al, N, m):
    if m == 0:
        return mp.mpf(1)
    a = mp.mpf(al) * (N - 1) - 1
    b = mp.mpf(al) - 1
    return (2 * m + a + b + 1) * mp.rf(a + 1, m) * mp.rf(a + b + 1, m) / ((a + b + 1) * mp.factorial(m) * mp.rf(b + 1, m))


def physical_C(al, N, beta, t_grid, M):
    c = [cross_c(al, N, beta, m) for m in range(M + 2)]
    lams = []
    for m in range(M):
        _, _, A, G = pq_AG(al, N, m)
        rp = c[m + 1] / c[m]
        v = G * (1 / rp - rp) - (A * (1 / (c[m] / c[m - 1]) - c[m] / c[m - 1]) if m >= 1 else 0)
        lams.append(cross_dim(al, N, m) * c[m] * v)
    out = []
    for t in t_grid:
        R = eval_R_all(al, N, t, M)
        s = sum(lams[m] * R[m] for m in range(M))
        out.append(float(s / mp.exp(mp.mpf(beta) * mp.mpf(t))))
    return out


def save_fig(fig, stem):
    fig.savefig(FIG_DIR / f"{stem}.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))

    # Panel (a): Spectral multiplier Lambda_m vs mode m and Goldstone limit
    ms = np.arange(0, 21)
    cases = [
        (r"3D $\mathbb{R}P^2$ (LL, $\beta=1.6164$)", 0.5, 3, 1.6164, "#1f77b4", "o"),
        (r"3D $\mathbb{R}P^9$ ($\beta=6.5854$)", 0.5, 10, 6.5854, "#d62728", "s"),
        (r"3D $\mathbb{C}P^9$ ($\beta=11.5727$)", 1.0, 10, 11.5727, "#2ca02c", "^"),
    ]
    for label, al, N, beta, col, mk in cases:
        lams = lambda_seq(al, N, beta, 21)
        ax1.plot(ms, lams, marker=mk, ms=4.2, lw=1.6, color=col, label=label)
        gold = 2 * al * (N - 1) / beta
        ax1.axhline(gold, color=col, ls=":", lw=1.1, alpha=0.8)
    # Show monotone tail envelope U_mon(m) for 3D RP^9
    u_ms = np.arange(3, 21)
    u_vals = [U_mon_val(0.5, 10, 6.5854, int(m)) for m in u_ms]
    ax1.plot(u_ms, u_vals, ls="--", lw=1.3, color="#d62728", alpha=0.75, label=r"$U_{\mathrm{mon}}(m)$ tail ($\mathbb{R}P^9$)")
    # Annotate FSS ceiling for 3D RP^9 (8.20) vs Goldstone (1.37)
    ax1.annotate(r"Goldstone limit $\Lambda_\infty = \dim_{\mathbb{R}}(\mathbb{F}P^{N-1})/\beta$",
                 xy=(14, 1.37), xytext=(4.5, 0.55),
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"), fontsize=8.0)
    ax1.text(12.2, 3.65, r"FSS for $\mathbb{R}P^9$: $8.20$ (off-scale!)", fontsize=7.8,
             color="#d62728", bbox=dict(boxstyle="round,pad=0.25", fc="#fff0f0", ec="#d62728", lw=0.7))
    ax1.set_xlabel(r"Spherical-harmonic mode index $m$")
    ax1.set_ylabel(r"Spectral multiplier $\Lambda_m(\beta)$")
    ax1.set_title(r"(a) Monotone decay $\Lambda_0 \to \dim_{\mathbb{R}}(\mathbb{F}P^{N-1})/\beta$")
    ax1.set_ylim(0.3, 4.15)
    ax1.legend(loc="upper right", frameon=False, fontsize=7.6)
    ax1.grid(alpha=0.22)

    # Panel (b): Brascamp-Lieb quadratic sandwich on r_{m+1} for CP^{39} (N=40, tb=1.5)
    al, N, tb = mp.mpf(1), 40, mp.mpf("1.5")
    a, b, beta = al, al * N, tb * al * N
    ms_b = np.arange(0, 41)
    c = [cross_c(al, N, beta, int(m)) for m in range(42)]
    r_true = [float(c[m + 1] / c[m]) for m in range(41)]
    r_lo, r_hi, r_lim = [], [], []
    for m in range(41):
        B = 2 * m + b - beta
        mu_hi = (-B + mp.sqrt(B**2 + 4 * beta * (m + a))) / (2 * beta)
        eps = beta / (2 * m + b - 2)
        disc_lo = B**2 + 4 * beta * (m + a - eps)
        mu_lo = (-B + mp.sqrt(disc_lo)) / (2 * beta) if disc_lo > 0 else mp.mpf(0)
        r_hi.append(float(((2 * m + b) * mu_hi - (m + a)) / (m + b - a)))
        r_lo.append(float(((2 * m + b) * mu_lo - (m + a)) / (m + b - a)))
        u = mp.mpf(m) / b
        Bl = (1 + 2 * u)**2 / tb - 1
        rl = float((-Bl + mp.sqrt(Bl**2 + 4 * (1 + u) * u)) / (2 * (1 + u))) if u > 0 else float(1 - 1 / tb)
        r_lim.append(rl)

    u_grid = ms_b / 40.0
    ax2.fill_between(u_grid, r_lo, r_hi, color="#1f77b4", alpha=0.22, label=r"Brascamp–Lieb sandwich $[r_m^{\mathrm{lo}}, r_m^{\mathrm{hi}}]$")
    ax2.plot(u_grid, r_true, color="#1f77b4", lw=1.8, label=r"Exact $r_{m+1}=c_{m+1}/c_m$ ($\mathbb{C}P^{39}$)")
    ax2.plot(u_grid, r_lim, color="#d62728", ls="--", lw=1.4, label=r"Large-$N$ limit $r^*(u)$")
    ax2.set_xlabel(r"Rescaled mode $u = m / (\alpha N)$")
    ax2.set_ylabel(r"Eigenvalue ratio $r_{m+1}(\beta)$")
    ax2.set_title(r"(b) Brascamp–Lieb quadratic sandwich ($\mathbb{C}P^{39},\,\tilde{\beta}=1.5$)")
    ax2.legend(loc="upper right", frameon=False, fontsize=7.8)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    save_fig(fig, "fig1_spectral_multiplier_goldstone")


def make_fig2(report):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    I3 = 0.5054620197
    I4 = 0.3098667805

    # Panel (a): Log-log breaking of Theta(N^2) FSS barrier to O(alpha*N) in 3D
    styles = {
        "RP": ("#1f77b4", "o", 0.5, r"$\mathbb{R}P^{N-1}$ ($\alpha=\frac{1}{2}$)"),
        "CP": ("#d62728", "s", 1.0, r"$\mathbb{C}P^{N-1}$ ($\alpha=1$)"),
        "HP": ("#2ca02c", "^", 2.0, r"$\mathbb{H}P^{N-1}$ ($\alpha=2$)"),
    }
    Ns_cont = np.geomspace(3, 45, 80)
    for fam, (col, mk, al, lab) in styles.items():
        rows = [r for r in report["benchmarks"] if r["d"] == 3 and r["family"] == fam]
        ns = [r["N"] for r in rows]
        bs = [float(Fraction(r["beta_cert"])) for r in rows]
        fsss = [al * n * n * I3 / 2.0 + n * I3 / 2.0 for n in Ns_cont]
        ax1.loglog(Ns_cont, fsss, color=col, ls="--", lw=1.1, alpha=0.65)
        ax1.loglog(ns, bs, color=col, marker=mk, ms=5.0, lw=1.8, label=lab + " (Spectral-RP)")
    # Reference slope lines
    ax1.loglog(Ns_cont, 4 * 0.5 * Ns_cont, color="#444444", ls=":", lw=1.2, label=r"Universal non-asymp. $2N$ ($\mathbb{R}P^{N-1}$)")
    ax1.annotate(r"1976 FSS / 1982 AZ: $\Theta(\alpha N^2)$", xy=(25, 0.5 * 25 * 25 * I3 / 2),
                 xytext=(5.5, 160), arrowprops=dict(arrowstyle="->", lw=0.9, color="#333333"), fontsize=8.0)
    ax1.annotate(r"Spectral-RP: $O(\alpha N)$ ($8.0\times$ sharper at $N=40$)", xy=(38, 50),
                 xytext=(4.5, 1.15), arrowprops=dict(arrowstyle="->", lw=0.9, color="#d62728"), fontsize=7.8, color="#d62728")
    ax1.set_xlabel(r"Projective dimension parameter $N$")
    ax1.set_ylabel(r"Certified critical upper bound $\beta_c^{\mathrm{LRO}}$ on $\mathbb{Z}^3$")
    ax1.set_title(r"(a) Shattering $\Theta(\alpha N^2)$ FSS to optimal linear $O(\alpha N)$")
    ax1.legend(loc="upper left", frameon=False, fontsize=7.3)
    ax1.grid(which="both", alpha=0.2)

    # Panel (b): Universal collapse beta_cert / (alpha * N) -> gamma_SRP(d)
    g3 = (1 + math.sqrt(1 + I3**2)) / (1 - I3 + math.sqrt(1 + I3**2))
    g4 = (1 + math.sqrt(1 + I4**2)) / (1 - I4 + math.sqrt(1 + I4**2))
    for fam, (col, mk, al, lab) in styles.items():
        rows3 = [r for r in report["benchmarks"] if r["d"] == 3 and r["family"] == fam]
        ax2.plot([r["N"] for r in rows3], [float(Fraction(r["beta_cert"])) / (al * r["N"]) for r in rows3],
                 color=col, marker=mk, ms=4.8, lw=1.6, label=f"3D {fam}$^{{N-1}}$")
        rows4 = [r for r in report["benchmarks"] if r["d"] == 4 and r["family"] == fam]
        if len(rows4) >= 2:
            ax2.plot([r["N"] for r in rows4], [float(Fraction(r["beta_cert"])) / (al * r["N"]) for r in rows4],
                     color=col, marker=mk, ms=4.0, lw=1.2, ls="--", alpha=0.75, label=f"4D {fam}$^{{N-1}}$")
    ax2.axhline(g3, color="#111111", ls=":", lw=1.3, label=rf"$\gamma_{{\mathrm{{SRP}}}}(3) = {g3:.4f}$")
    ax2.axhline(g4, color="#666666", ls="-.", lw=1.2, label=rf"$\gamma_{{\mathrm{{SRP}}}}(4) = {g4:.4f}$")
    ax2.set_xscale("log")
    ax2.set_xlabel(r"Projective dimension parameter $N$")
    ax2.set_ylabel(r"Normalized threshold $\beta_{\mathrm{cert}} / (\alpha N)$")
    ax2.set_title(r"(b) Division-algebra-universal collapse to $\gamma_{\mathrm{SRP}}(d)$")
    ax2.set_ylim(0.55, 1.48)
    ax2.legend(loc="lower right", ncol=2, frameon=False, fontsize=7.2)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    save_fig(fig, "fig2_breaking_n2_barrier")


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))

    # Panel (a): 3D Lebwohl-Lasher (RP^2) & CP^2 / HP^2 critical-point comparison
    models = [r"3D $\mathbb{R}P^2$ (LL)", r"3D $\mathbb{C}P^2$", r"3D $\mathbb{H}P^2$"]
    y_pos = np.arange(len(models))
    dob = [0.3365, 0.3365, 0.3365]
    cert = [1.6164, 2.5672, 4.4700]
    fss = [1.8955, 3.0328, 5.3074]
    # Normalize by FSS to display cleanly on a single comparative bar chart!
    dob_n = [a / b for a, b in zip(dob, fss)]
    cert_n = [a / b for a, b in zip(cert, fss)]
    mc_ll = 1.3363 / 1.8955  # exact 3D Lebwohl-Lasher MC ratio!

    ax1.barh(y_pos, [1.0] * 3, height=0.45, color="#e6e6e6", edgecolor="#888888", lw=0.8, label="1976 FSS / 1982 AZ (= 1.00)")
    ax1.barh(y_pos, cert_n, height=0.45, color="#1f77b4", alpha=0.85, label="Certified Spectral-RP upper bound")
    ax1.barh(y_pos, dob_n, height=0.45, color="#2ca02c", alpha=0.85, label="Certified Dobrushin lower bound")
    ax1.plot([mc_ll, mc_ll], [-0.32, 0.32], color="#d62728", lw=2.5, label=r"3D LL Monte Carlo ($\beta_c \approx 1.3363$)")
    for i, (c_v, f_v, cn) in enumerate(zip(cert, fss, cert_n)):
        ax1.text(cn + 0.015, i, f"{c_v:.4f} / {f_v:.4f}", va="center", fontsize=7.8, fontweight="bold")
    ax1.annotate(r"50% of 44-yr LL gap closed!" + "\n" + r"($T_c^* > 0.9280$ vs FSS $0.7914$)",
                 xy=(mc_ll, 0.25), xytext=(0.35, 0.58),
                 arrowprops=dict(arrowstyle="->", lw=1.0, color="#d62728"), fontsize=7.8, color="#d62728")
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(models)
    ax1.set_xlim(0, 1.28)
    ax1.set_xlabel(r"Inverse critical coupling normalized by FSS ($\beta / \beta_c^{\mathrm{FSS}}$)")
    ax1.set_title(r"(a) Certified 3D $N=3$ projective bounds & Lebwohl–Lasher")
    ax1.legend(loc="lower right", frameon=False, fontsize=7.3)
    ax1.grid(axis="x", alpha=0.22)

    # Panel (b): Exact O(d^-2) FSS beating coefficient across d = 3..20!
    ds = np.arange(3, 21)
    # Compute accurate I_d for d = 3..20 via Gauss-Laguerre / direct integration of (e^{-t} I_0(t))^d
    # Wait: use exact mpmath for d=3..20!
    def watson_num(dv):
        if dv == 3:
            return 0.505462019717326
        if dv == 4:
            return 0.309866780462849
        if dv == 5:
            return 0.231261580800547
        # High-d accurate quadrature of (e^{-t} I_0(t))^d
        return float(mp.quad(lambda t: (mp.exp(-t) * mp.besseli(0, t))**dv, [0, 5, 25, 100]))

    Ids = [watson_num(int(dv)) for dv in ds]
    curves = [
        (r"$\mathbb{R}P^2$ ($N=3,\alpha=\frac{1}{2}$): $\to 75/56$", 0.5, 3, 75 / 56, "#1f77b4", "o"),
        (r"$\mathbb{C}P^2$ ($N=3,\alpha=1$): $\to 12/5$", 1.0, 3, 12 / 5, "#d62728", "s"),
        (r"$\mathbb{R}P^3$ ($N=4,\alpha=\frac{1}{2}$): $\to 9/2$", 0.5, 4, 4.5, "#2ca02c", "^"),
        (r"$O(3)=\mathbb{C}P^1$ ($N=2$): $\to 0$ (Cycle #24)", 1.0, 2, 0.0, "#7f7f7f", "x"),
    ]
    for lab, al, N, asymp, col, mk in curves:
        diffs = []
        for dv, Id in zip(ds, Ids):
            fss_v = N * (al * N + 1) * Id / 2.0
            rc = Id / (1 + math.sqrt(1 + Id**2))
            lo, hi = 0.05 * al * N / dv, fss_v
            for _ in range(55):
                mid = 0.5 * (lo + hi)
                c0 = float(mp.hyp1f1(al, al * N, mid))
                c1 = float(mid * al / (al * N * (al * N + 1)) * mp.hyp1f1(al + 1, al * N + 2, mid))
                if c1 / c0 > rc:
                    hi = mid
                else:
                    lo = mid
            diffs.append((dv**2) * (fss_v - hi))
        ax2.plot(ds, diffs, color=col, marker=mk, ms=3.8, lw=1.5, label=lab)
        if asymp > 0:
            ax2.axhline(asymp, color=col, ls=":", lw=1.0, alpha=0.8)
    ax2.set_xlabel(r"Lattice dimension $d$")
    ax2.set_ylabel(r"Rescaled FSS improvement $d^2(\beta_c^{\mathrm{FSS}} - \beta_c^{\mathrm{SRP}})$")
    ax2.set_title(r"(b) Exact $O(d^{-2})$ FSS breaking for $N \geq 3$ (vs. $O(d^{-3})$ at $N=2$)")
    ax2.legend(loc="center right", frameon=False, fontsize=7.4)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    save_fig(fig, "fig3_lebwohl_lasher_and_high_d")


def make_fig4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))

    # Panel (a): Physical-space kernel C(t; beta) vs Spectral-RP ceiling Lambda_0!
    ts = np.linspace(0.0, 1.0, 41)
    for lab, al, N, beta, col in [
        (r"3D $\mathbb{R}P^2$ ($\beta=1.6164$)", 0.5, 3, 1.6164, "#1f77b4"),
        (r"3D $\mathbb{R}P^9$ ($\beta=6.5854$)", 0.5, 10, 6.5854, "#d62728"),
        (r"3D $\mathbb{C}P^9$ ($\beta=11.5727$)", 1.0, 10, 11.5727, "#2ca02c"),
    ]:
        M = max(35, int(2.6 * beta) + 25)
        vals = physical_C(al, N, beta, ts, M)
        lam0 = lambda_seq(al, N, beta, 2)[0]
        ax1.plot(ts, vals, color=col, lw=1.8, label=lab)
        ax1.axhline(lam0, color=col, ls="--", lw=1.2, alpha=0.85)
    ax1.annotate(r"Dashed lines: Spectral-RP ceiling $\Lambda_0(\beta)$" + "\n" + r"(strictly beats pointwise $C(0;\beta)$!)",
                 xy=(0.08, 3.56), xytext=(0.24, 4.35),
                 arrowprops=dict(arrowstyle="->", lw=0.9, color="#d62728"), fontsize=7.8, color="#333333")
    ax1.set_xlabel(r"Projective overlap $t = |\langle u, v\rangle|^2$")
    ax1.set_ylabel(r"Commutator-rotation kernel $C_{\mathbb{F}P^{N-1}}(t;\,\beta)$")
    ax1.set_title(r"(a) Physical-space $C(t;\beta)$ vs. Spectral-RP ceiling $\Lambda_0$")
    ax1.legend(loc="upper right", frameon=False, fontsize=7.8)
    ax1.grid(alpha=0.22)

    # Panel (b): Large-N universal master curve C_inf(t; tb=2.0) and phase transition at t_c = (1 - 1/tb)^2 = 0.25
    ts2 = np.linspace(0.0, 1.0, 51)
    for lab, al, N, col, ls in [
        (r"$\mathbb{R}P^{39}$ ($\alpha=\frac{1}{2}, N=40$)", 0.5, 40, "#1f77b4", "-"),
        (r"$\mathbb{C}P^{39}$ ($\alpha=1, N=40$)", 1.0, 40, "#d62728", "--"),
        (r"$\mathbb{H}P^{19}$ ($\alpha=2, N=20$)", 2.0, 20, "#2ca02c", "-."),
    ]:
        beta = 2.0 * al * N
        M = int(2.6 * beta) + 35
        vals = physical_C(al, N, beta, ts2, M)
        ax2.plot(ts2, vals, color=col, ls=ls, lw=1.7, label=lab)
    ts_hi = np.linspace(0.25, 1.0, 60)
    ax2.plot(ts_hi, 1.0 + 0.25 / ts_hi, color="#111111", ls=":", lw=2.0, label=r"Exact $t \geq t_c$: $\frac{2}{\tilde{\beta}} + \frac{1}{\tilde{\beta}^2 t}$")
    ax2.axvline(0.25, color="#666666", ls="--", lw=1.0, alpha=0.8)
    ax2.plot([0.0], [4.0], marker="*", ms=9, color="#111111", label=r"Exact $t=0$: $\frac{2\tilde{\beta}}{\tilde{\beta}-1} = 4$")
    ax2.text(0.27, 3.35, r"$t_c = (1 - 1/\tilde{\beta})^2 = 0.25$", fontsize=8.0, color="#444444")
    ax2.set_xlabel(r"Projective overlap $t = |\langle u, v\rangle|^2$")
    ax2.set_ylabel(r"Kernel $C_{\mathbb{F}P^{N-1}}(t;\,2\alpha N)$")
    ax2.set_title(r"(b) Large-$N$ division-algebra collapse at $\tilde{\beta} = 2$")
    ax2.set_ylim(0.9, 4.35)
    ax2.legend(loc="upper right", frameon=False, fontsize=7.5)
    ax2.grid(alpha=0.22)

    fig.tight_layout()
    save_fig(fig, "fig4_physical_kernel_phase_transition")


def main():
    report = json.loads(REPORT_PATH.read_text(encoding="utf-8"))
    make_fig1()
    make_fig2(report)
    make_fig3()
    make_fig4()
    print("Generated all 4 figures (PDF+PNG) in", FIG_DIR)


if __name__ == "__main__":
    main()

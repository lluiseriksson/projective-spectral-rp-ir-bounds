# Spectral Reflection-Positivity Trace-Ratio Bounds, Exact Kummer–Turán Decomposition, and Breaking the $\Theta(N^2)$ Fröhlich–Simon–Spencer Barrier to Linear $O(\alpha N)$ Scaling for Projective Spin Models $\mathbb{F}P^{N-1}$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**AIRR Record:** `ARR-2026-7QXF52VMVG9TN8XC` ([airr.science/papers/ARR-2026-7QXF52VMVG9TN8XC/](https://airr.science/papers/ARR-2026-7QXF52VMVG9TN8XC/))  
**License:** MIT

---

## Overview

For forty-four years, the sharpest universal rigorous upper bound on the inverse ordering temperature $\beta_c^{\mathrm{LRO}}(\mathbb{F}P^{N-1}, \mathbb{Z}^d)$ of continuous-symmetry projective spin models—including real nematic liquid crystals $\mathbb{R}P^{N-1}$ (Lebwohl–Lasher at $N=3$), complex gauge-invariant $\mathbb{C}P^{N-1}$ sigma models, and quaternionic $\mathbb{H}P^{N-1}$ models on $\mathbb{Z}^d$ ($d \ge 3$)—was the Fröhlich–Simon–Spencer (1976) / Angelescu–Zagrebnov (1982) matrix-order-parameter bound:

$$\beta_c^{\mathrm{FSS}}(\mathbb{F}P^{N-1}, \mathbb{Z}^d) = \frac{N(\alpha N + 1)}{2}\, I_d = \Theta(\alpha N^2), \qquad \alpha = \frac{1}{2}\dim_{\mathbb{R}}\mathbb{F} \in \left\{\tfrac{1}{2}, 1, 2\right\}.$$

This repository accompanies our paper proving four main theorems that break this $\Theta(\alpha N^2)$ barrier to linear $O(\alpha N)$ scaling across all dimensions $d \ge 3$, all $N \ge 3$, and all three division algebras $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$:

1. **Theorem 1 (Spectral Reflection-Positivity Trace-Ratio Inequality — Universal for Compact Gelfand Pairs):** Bond-bisecting reflection positivity across the cut hyperplane of $e_0=(0,e_1)$ on any even periodic torus $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^d$ forces the exterior two-site marginal $\Psi_{\Lambda_L\setminus\{e_0\}}$ to be $G$-invariant and positive semidefinite ($\psi_m \ge 0$), yielding
   $$\mathbb{E}_{\Lambda_L,\beta}[C_Q(u_0,u_{e_1})] = \frac{\operatorname{Tr}(\Psi(C_Q\cdot K))}{\operatorname{Tr}(\Psi K)} = \frac{\sum_{m=0}^\infty d_m \psi_m c_m \Lambda_m}{\sum_{m=0}^\infty d_m \psi_m c_m} \le \sup_{m\ge 0} \Lambda_m(\beta).$$
2. **Theorem 2 (Exact Kummer–Turán Spectral Decomposition & Intrinsic-Dimension Goldstone Limit):** Exact confluent hypergeometric eigenvalues $c_m^{(\alpha)}(\beta) = \beta^m \frac{(\alpha)_m}{(\alpha N)_{2m}}{}_1F_1(m+\alpha;2m+\alpha N;\beta)$, strictly positive three-term identity $p_m(r_m^{-1}-1) + q_m(1-r_{m+1}) = (\alpha N + 2m - 1)/\beta$, exact intrinsic-dimension Goldstone limit $\lim_{m\to\infty}\Lambda_m(\beta) = \frac{2\alpha(N-1)}{\beta} = \frac{\dim_{\mathbb{R}}(\mathbb{F}P^{N-1})}{\beta}$, strictly decreasing closed-form tail upper bound $U_{\mathrm{mon}}(m)$, and exact $O(d^{-2})$ FSS breaking for all $N \ge 3$.
3. **Theorem 3 (Breaking $\Theta(\alpha N^2)$ to Linear $O(\alpha N)$ Scaling):**
   - **Non-asymptotic universal bound:** $\beta_c^{\mathrm{LRO}}(\mathbb{F}P^{N-1}, \mathbb{Z}^d) \le 4\alpha N$ ($2N$ for $\mathbb{R}P^{N-1}$, $4N$ for $\mathbb{C}P^{N-1}$, $8N$ for $\mathbb{H}P^{N-1}$) for all $d \ge 3$, $N \ge 3$, $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$.
   - **Exact division-algebra-universal large-$N$ constant:**
     $$\limsup_{N\to\infty} \frac{\beta_c^{\mathrm{LRO}}(\mathbb{F}P^{N-1}, \mathbb{Z}^d)}{\alpha N} \le \gamma_{\mathrm{SRP}}(d) := \frac{1 + \sqrt{1 + I_d^2}}{1 - I_d + \sqrt{1 + I_d^2}}$$
     with $\gamma_{\mathrm{SRP}}(3) = 1.312975\dots$, $\gamma_{\mathrm{SRP}}(4) = 1.178388\dots$, and $\gamma_{\mathrm{SRP}}(5) = 1.128827\dots$.
4. **Theorem 4 (24 Machine-Checked Zero-Float Exact-$\mathbb{Q}$ Full Half-Line $[\beta_{\mathrm{cert}}, \infty)$ & Lean 4.36.0 Benchmarks):** Paired with exact Dobrushin uniqueness lower bounds $\log\frac{2d+1}{2d-1}$ ($0.336472$ in $d=3$, $0.251314$ in $d=4$, $0.200670$ in $d=5$).

### Highlight Certified Benchmarks

| Model | $d$ | Dobrushin LB | **Certified $\beta_{\mathrm{cert}}$** | Classical FSS | Speedup vs. FSS | Key Milestone |
|---|---:|---:|---:|---:|---:|---|
| **$\mathbb{R}P^2$ (Lebwohl–Lasher)** | 3 | `0.336472` | **`4041/2500 = 1.6164`** | `1.8955` | `1.17×` | **$T_c^* > 0.9279$ (closes `49.9%` of 44-yr $\beta_c$ gap / `41.3%` in $T_c^*$)** |
| **$\mathbb{R}P^{39}$ ($N=40$)** | 3 | `0.336472` | **`27749/1000 = 27.749`** | `212.294` | **`7.65×`** | Breaks $\Theta(N^2)$ barrier |
| **$\mathbb{C}P^{39}$ ($N=40$)** | 3 | `0.336472` | **`5193/100 = 51.930`** | `414.479` | **`7.98×`** | Breaks $\Theta(N^2)$ barrier |
| **$\mathbb{H}P^{19}$ ($N=20$)** | 3 | `0.336472` | **`23841/500 = 47.682`** | `207.239` | **`4.35×`** | Quaternionic linear-$N$ breakthrough |
| **$\mathbb{R}P^{39}$ ($N=40$)** | 4 | `0.251314` | **`11923/500 = 23.846`** | `130.142` | **`5.46×`** | 4D exact-$\mathbb{Q}$ Watson $I_4$ certified |

---

## Repository Structure

```text
├── certificates/
│   └── projective_certs.json           # 24 exact rational certificates (beta_cert, M_cut)
├── lean/
│   └── ProjectiveSpectralRPBounds.lean # 12 standalone pure-Init Lean 4.36.0 theorems (0 imports, 0 sorry)
├── paper/
│   ├── paper.tex                       # Full LaTeX manuscript
│   ├── paper.pdf                       # Compiled canonical PDF
│   └── figures/                        # 4 publication-grade 300-DPI PDF+PNG figures
├── results/
│   └── zero_float_report.json          # Output of AST-audited zero-float exact-Q verifier
├── src/
│   ├── discover_certificates.py        # High-precision mpmath certificate finder
│   ├── verify_zero_float.py            # AST-audited stdlib-only exact-Q verifier (24/24 half-line in ~4.9s)
│   └── generate_figures.py             # Reproduces all 4 paper figures
├── tests/
│   └── test_verify.py                  # Regression suite (JSON <-> Lean <-> LaTeX Table 1 parity)
├── LICENSE                             # MIT License
└── README.md
```

---

## Independent Reproduction

### 1. Zero-Float Exact-$\mathbb{Q}$ Full Half-Line Certification (Stdlib-Only Python 3, ~4.9s)
```bash
python3 src/verify_zero_float.py
```
Audits its own AST (forbidding floating-point literals, `float` references, and non-stdlib imports), certifies exact rational intervals for Watson integrals $I_3, I_4, I_5$ and Dobrushin lower bounds, and certifies all 24 benchmarks across the entire half-line $[\beta_{\mathrm{cert}}, \infty)$ via exact-$\mathbb{Q}$ $\beta$-interval monotonicity on $[\beta_{\mathrm{cert}}, \min(\beta_c^{\mathrm{FSS,hi}} + 10^{-3}, 4\alpha N)]$ paired with classical FSS / Theorem 1.3(a) above the cap.

### 2. Standalone Pure-`Init` Lean 4.36.0 Verification
```bash
lean -DwarningAsError=true lean/ProjectiveSpectralRPBounds.lean
```
Compiles all 12 theorems with zero external imports, zero `sorry`, zero `native_decide`, and standard core axioms only (zero axioms on Theorems 9–11).

### 3. Regression Tests (JSON $\leftrightarrow$ Lean $\leftrightarrow$ LaTeX Table 1)
```bash
pytest -q
```
Verifies all 6 regression checks including exact parity between `certificates/projective_certs.json`, `results/zero_float_report.json`, all 24 Lean Theorem 10 tuples, and every row of Table 1 in `paper/paper.tex`.

### 4. Recompile Paper & Figures
```bash
python3 src/generate_figures.py
cd paper && pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```

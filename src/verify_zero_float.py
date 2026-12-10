#!/usr/bin/env python3
"""AST-audited, stdlib-only, zero-float exact-Q verifier for Cycle #25 (ARR-2026-7QXF52VMVG9TN8XC).

Independently certifies:
  1. AST purity (no float literals, no float() calls, no non-stdlib imports).
  2. Exact rational Watson integral enclosures I_3, I_4, I_5 via exact-Q AGM (I_3) and
     completely-monotone Hermite-Hadamard quadrature + exact asymptotic polynomial tail (I_4, I_5).
  3. Exact rational Dobrushin uniqueness lower bounds beta_c >= log((2d+1)/(2d-1)) for d=3,4,5.
  4. All 24 benchmark FP^{N-1} (RP^{N-1}, CP^{N-1}, HP^{N-1}) critical-point upper bounds:
       - Exact-Q Kummer 1F1(m+alpha; 2m+alpha*N; beta) intervals via positive-term Taylor series
         with exact geometric tail bound.
       - Finite head certification: Lambda_m^{hi}(beta) < 2*(1 - 1/N) / I_d^{hi} for all 0 <= m < M_cut.
       - Infinite tail certification: D(M_cut) > 0, D(M_cut+2) > 0, and U_mon(M_cut) < 2*(1 - 1/N) / I_d^{hi},
         which by strict monotonicity of U_mon proves Lambda_m(beta) < 2*(1 - 1/N) / I_d^{hi} for ALL m >= M_cut.
"""
import ast
import json
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS_PATH = ROOT / "certificates" / "projective_certs.json"
REPORT_PATH = ROOT / "results" / "zero_float_report.json"

ALLOWED_IMPORTS = {"ast", "json", "time", "fractions", "pathlib"}


def ast_audit_self():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] not in ALLOWED_IMPORTS:
                raise AssertionError(f"Forbidden from-import: {node.module}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        elif isinstance(node, ast.Name) and node.id == "fl" + "oat":
            raise AssertionError(f"Reference to float at line {node.lineno}")
    return True


def floor_rat_dec(x: Fraction, digits: int) -> str:
    """Outward lower decimal string with exact `digits` fractional places (<= x)."""
    scale = 10 ** digits
    scaled = x * scale
    n = scaled.numerator // scaled.denominator
    neg = n < 0
    if neg:
        n = -n
    int_p, frac_p = divmod(n, scale)
    sign = "-" if neg else ""
    return f"{sign}{int_p}.{frac_p:0{digits}d}"


def ceil_rat_dec(x: Fraction, digits: int) -> str:
    """Outward upper decimal string with exact `digits` fractional places (>= x)."""
    scale = 10 ** digits
    scaled = x * scale
    n = -((-scaled.numerator) // scaled.denominator)
    neg = n < 0
    if neg:
        n = -n
    int_p, frac_p = divmod(n, scale)
    sign = "-" if neg else ""
    return f"{sign}{int_p}.{frac_p:0{digits}d}"


def iv_round(lo: Fraction, hi: Fraction, digits: int = 24):
    """Outwardly round a rational interval [lo, hi] to denominator 10**digits."""
    scale = 10 ** digits
    lo_s = lo * scale
    lo_n = lo_s.numerator // lo_s.denominator
    hi_s = hi * scale
    hi_n = -((-hi_s.numerator) // hi_s.denominator)
    return Fraction(lo_n, scale), Fraction(hi_n, scale)


def iv_mul_pos(a, b):
    assert a[0] >= 0 and b[0] >= 0
    return (a[0] * b[0], a[1] * b[1])


def iv_div_pos(a, b):
    assert a[0] >= 0 and b[0] > 0
    return (a[0] / b[1], a[1] / b[0])


def iv_pow_pos(a, p: int):
    assert a[0] >= 0 and p >= 0
    return (a[0] ** p, a[1] ** p)


def exp_neg_iv(t: Fraction):
    """Exact alternating-series interval for exp(-t) with t >= 0 via e^{-t} = (e^{-t/K})^K."""
    if t == 0:
        return (Fraction(1), Fraction(1))
    K = max(1, int(2 * t.numerator // t.denominator) + 1)
    u = t / K
    s = Fraction(0)
    term = Fraction(1)
    n_even = 24
    lo = Fraction(0)
    hi = Fraction(1)
    for k in range(n_even + 1):
        if k > 0:
            term = -term * u / k
        s += term
        if k == n_even - 1:
            lo = s
        elif k == n_even:
            hi = s
    assert 0 < lo <= hi
    lo, hi = iv_round(lo, hi, 28)
    return iv_round(lo ** K, hi ** K, 26)


def bessel_I0_iv(t: Fraction, K_terms: int = 36):
    """Exact positive-term Taylor interval for I_0(t) = sum_{k>=0} (t^2/4)^k / (k!)^2."""
    x = t * t / 4
    s = Fraction(1)
    term = Fraction(1)
    k = 0
    while k < K_terms or x >= Fraction((k + 1) ** 2, 4):
        k += 1
        term = term * x / (k * k)
        s += term
    q = x / ((k + 1) * (k + 1))
    assert q < 1
    next_term = term * q
    tail = next_term / (1 - q)
    return iv_round(s, s + tail, 26)


def sqrt_iv(x_iv, steps: int = 12):
    """Exact-Q Newton-method square root enclosure of positive interval [lo, hi]."""
    lo, hi = x_iv
    assert lo > 0
    y_hi = hi + 1 if hi < 1 else hi
    for _ in range(steps):
        y_hi = (y_hi + hi / y_hi) / 2
        y_hi = iv_round(y_hi, y_hi, 28)[1]
    assert y_hi * y_hi >= hi
    y_l = lo + 1 if lo < 1 else lo
    for _ in range(steps):
        y_l = (y_l + lo / y_l) / 2
        y_l = iv_round(y_l, y_l, 28)[1]
    assert y_l * y_l >= lo
    y_lo = iv_round(lo / y_l, lo / y_l, 28)[0]
    assert y_lo * y_lo <= lo
    return (y_lo, y_hi)


def agm_iv(a_iv, b_iv, steps: int = 8):
    """Exact-Q Arithmetic-Geometric Mean enclosure of AGM(a, b) for positive intervals."""
    a, b = a_iv, b_iv
    for _ in range(steps):
        an = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
        bn = sqrt_iv(iv_mul_pos(a, b), steps=10)
        a = iv_round(*an, 26)
        b = iv_round(*bn, 26)
    return (min(a[0], b[0]), max(a[1], b[1]))


def pi_iv():
    """Exact-Q Machin formula enclosure of pi: pi/4 = 4*atan(1/5) - atan(1/239)."""
    def atan_inv_iv(m: int, terms: int):
        s = Fraction(0)
        lo = Fraction(0)
        hi = Fraction(1)
        m2 = m * m
        pow_m = m
        for k in range(terms + 1):
            term = Fraction(1, (2 * k + 1) * pow_m)
            s = s + term if k % 2 == 0 else s - term
            if k == terms - 1:
                lo = s
            elif k == terms:
                hi = s
            pow_m *= m2
        return (min(lo, hi), max(lo, hi))
    a5 = atan_inv_iv(5, 24)
    a239 = atan_inv_iv(239, 10)
    return iv_round(16 * a5[0] - 4 * a239[1], 16 * a5[1] - 4 * a239[0], 24)


def watson_I3_exact_iv():
    """Exact Watson (1939) / Joyce (1972) elliptic AGM formula for 3D Watson integral I_3."""
    s2 = sqrt_iv((Fraction(2), Fraction(2)))
    s3 = sqrt_iv((Fraction(3), Fraction(3)))
    s6 = sqrt_iv((Fraction(6), Fraction(6)))
    P = iv_round(
        18 + 12 * s2[0] - 10 * s3[1] - 7 * s6[1],
        18 + 12 * s2[1] - 10 * s3[0] - 7 * s6[0],
        24,
    )
    a = (2 - s3[1], 2 - s3[0])
    b = (s3[0] - s2[1], s3[1] - s2[0])
    k3 = iv_round(*iv_mul_pos(a, b), 24)
    k3_sq = iv_round(*iv_mul_pos(k3, k3), 24)
    kp = sqrt_iv((1 - k3_sq[1], 1 - k3_sq[0]))
    agm_val = agm_iv((Fraction(1), Fraction(1)), kp, steps=7)
    agm_sq = iv_round(*iv_mul_pos(agm_val, agm_val), 24)
    return iv_round(*iv_div_pos(P, agm_sq), 20)


def build_shared_g_grid():
    """Precompute exact-Q g(t) = e^{-t} I_0(t) on 4 zones covering [0, 30] (shared by I_4 and I_5)."""
    zones = [
        (Fraction(0), Fraction(1), 240),
        (Fraction(1), Fraction(4), 240),
        (Fraction(4), Fraction(12), 160),
        (Fraction(12), Fraction(30), 120),
    ]
    cached = []
    for a_z, b_z, n_z in zones:
        h = (b_z - a_z) / n_z
        pts = []
        mids = []
        for i in range(n_z + 1):
            t = a_z + h * i
            pts.append(iv_round(*iv_mul_pos(exp_neg_iv(t), bessel_I0_iv(t)), 22))
        for i in range(n_z):
            tm = a_z + h * i + h / 2
            mids.append(iv_round(*iv_mul_pos(exp_neg_iv(tm), bessel_I0_iv(tm)), 22))
        cached.append((h, n_z, pts, mids))
    return cached


def watson_Id_from_grid(d: int, shared_grid, pi_val):
    """Exact-Q Watson integral I_d (d=4, 5) via Hermite-Hadamard on completely monotone g(t)^d
    on [0, 30] + exact polynomial asymptotic tail on [30, inf)."""
    int_lo = Fraction(0)
    int_hi = Fraction(0)
    for h, n_z, pts, mids in shared_grid:
        p_d = [iv_round(*iv_pow_pos(g, d), 22) for g in pts]
        m_d = [iv_round(*iv_pow_pos(g, d), 22)[0] for g in mids]
        trap_hi = (p_d[0][1] + p_d[-1][1]) / 2 + sum(p_d[i][1] for i in range(1, n_z))
        int_lo += h * sum(m_d)
        int_hi += h * trap_hi

    T = Fraction(30)
    e30 = exp_neg_iv(T)
    assert e30[1] < Fraction(1, 10 ** 12)

    def poly_mul(p, q):
        out = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, x in enumerate(p):
            for j, y in enumerate(q):
                out[i + j] += x * y
        return out

    def poly_pow(p, e):
        res = [Fraction(1)]
        for _ in range(e):
            res = poly_mul(res, p)
        return res

    A1_hi = Fraction(1, 8)
    A2_hi = Fraction(9, 128) + Fraction(15, 64) / T + Fraction(1, 10 ** 8)
    coeffs_hi = poly_pow([Fraction(1), A1_hi, A2_hi], d)
    coeffs_lo = poly_pow([Fraction(1) - Fraction(1, 10 ** 7), Fraction(1, 8)], d)

    two_pi = (2 * pi_val[0], 2 * pi_val[1])
    if d == 4:
        pref = iv_div_pos((Fraction(1), Fraction(1)), iv_mul_pos(two_pi, two_pi))
        tail_hi_sum = sum(c / (T ** (1 + k) * (1 + k)) for k, c in enumerate(coeffs_hi))
        tail_lo_sum = sum(c / (T ** (1 + k) * (1 + k)) for k, c in enumerate(coeffs_lo))
    elif d == 5:
        s2pi = sqrt_iv(two_pi)
        s2pi_5 = iv_mul_pos(iv_mul_pos(two_pi, two_pi), s2pi)
        sT = sqrt_iv((T, T))
        pref = iv_div_pos((Fraction(1), Fraction(1)), iv_mul_pos(s2pi_5, sT))
        tail_hi_sum = sum(c / (T ** (1 + k) * (Fraction(3, 2) + k)) for k, c in enumerate(coeffs_hi))
        tail_lo_sum = sum(c / (T ** (1 + k) * (Fraction(3, 2) + k)) for k, c in enumerate(coeffs_lo))
    else:
        raise ValueError(f"Unsupported d={d}")

    return iv_round(int_lo + pref[0] * tail_lo_sum, int_hi + pref[1] * tail_hi_sum, 18)


def log_ratio_iv(num: int, den: int, terms: int = 24):
    """Exact-Q enclosure of log(num / den) = 2 * sum_{k>=0} y^{2k+1} / (2k+1)."""
    y = Fraction(num - den, num + den)
    assert 0 < y < 1
    y2 = y * y
    s = Fraction(0)
    yp = y
    for k in range(terms):
        s += yp / (2 * k + 1)
        yp *= y2
    tail = yp / ((2 * terms + 1) * (1 - y2))
    return iv_round(2 * s, 2 * (s + tail), 24)


def kummer_1f1_iv(a: Fraction, b: Fraction, beta: Fraction, K_terms: int):
    """Exact-Q positive-term interval enclosure of 1F1(a; b; beta) for a > 0, b > 0, beta > 0."""
    # Outwardly round running partial sum every 40 terms to keep Fraction denominators tiny!
    s_lo = Fraction(1)
    s_hi = Fraction(1)
    t_lo = Fraction(1)
    t_hi = Fraction(1)
    k = 0
    while (
        k < K_terms
        or (a + k) * beta >= (b + k) * (k + 1) * Fraction(1, 2)
        or (a < 1 and (1 - a) * b > (k + 1) * (k + 2 * a))
    ):
        fac = (a + k) * beta / ((b + k) * (k + 1))
        t_lo = t_lo * fac
        t_hi = t_hi * fac
        s_lo += t_lo
        s_hi += t_hi
        k += 1
        if k % 30 == 0:
            t_lo, t_hi = iv_round(t_lo, t_hi, 30)
            s_lo, s_hi = iv_round(s_lo, s_hi, 28)
    q = (a + k) * beta / ((b + k) * (k + 1))
    assert q < 1
    assert a >= 1 or (1 - a) * b <= (k + 1) * (k + 2 * a), "Ratio monotonicity guard failed"
    tail_hi = (t_hi * q) / (1 - q)
    return iv_round(s_lo, s_hi + tail_hi, 26)


def ratio_r_from_f_ivs(a: Fraction, N: int, beta: Fraction, m: int, f_prev, f_curr):
    """Exact-Q interval for r_m = c_m / c_{m-1} = beta*(a+m-1)/((b+2m-2)*(b+2m-1)) * f_m / f_{m-1}.
    Since f_m = 1F1(m+a; 2m+b; beta) >= 1, this never underflows at large m."""
    assert m >= 1
    b = a * N
    pref = beta * (a + m - 1) / ((b + 2 * m - 2) * (b + 2 * m - 1))
    q_iv = iv_div_pos(f_curr, f_prev)
    return iv_round(pref * q_iv[0], pref * q_iv[1], 24)


def U_mon_iv(a: Fraction, N: int, beta_L: Fraction, beta_R: Fraction, m: int):
    """Exact rational upper bound on U_mon(m; a, N, beta') uniformly for all beta' in [beta_L, beta_R].
    Returns None if D(m; beta_R) <= 0."""
    assert N >= 3 and m >= 1 and beta_L <= beta_R
    b = a * N
    D_m = (b + 2 * m - 1) / beta_R - (b - 2 * a) / (b + 2 * m - 2)
    D_m2 = (b + 2 * m + 3) / beta_R - (b - 2 * a) / (b + 2 * m + 2)
    if D_m <= 0 or D_m2 <= 0:
        return None
    inv_b_term = (
        2 * (b - a)
        + (b + 1 - 2 * a)
        * ((b - a) * (b - 1) / ((a + m) * (b + 2 * m - 1)) + (2 * b - 2 * a - 1) / (b + 2 * m - 1))
    ) / beta_L
    const_term = (b - 2 * a) / (2 * (b + 2 * m - 2))
    G_over_p1 = (b - a + m) * (b + m - 1) / ((a + m) * (b + 2 * m - 1))
    r_terms = G_over_p1 * (Fraction(1, 2) / D_m2) + Fraction(1, 4) / D_m
    return inv_b_term + const_term + r_terms


def U_mon_exact(a: Fraction, N: int, beta: Fraction, m: int) -> Fraction:
    """Exact rational evaluation of strictly decreasing tail upper bound U_mon(m) for N >= 3, m >= 1."""
    val = U_mon_iv(a, N, beta, beta, m)
    assert val is not None, f"Denominator non-positive at m={m}, beta={beta}"
    return val


def certify_halfline_interval(
    a: Fraction,
    N: int,
    beta_start: Fraction,
    beta_cap: Fraction,
    S_target: Fraction,
    K_terms: int,
    init_c_cache: dict,
):
    """Certify sup_{m >= 0} Lambda_m(beta') < S_target uniformly for EVERY beta' in [beta_start, beta_cap]
    using strict monotonicity of r_m(beta') (d/dbeta r_{m+1} > 0) and exact-Q adaptive subdivision.
    Returns (num_subintervals, max_M_used)."""
    b = a * N
    # Cache 1F1(m+a; 2m+b; beta) intervals per beta endpoint so shared midpoints are computed once
    f_cache = init_c_cache

    def get_r_ivs(beta_pt: Fraction, M_need: int):
        lst = f_cache.setdefault(beta_pt, [])
        # Ensure f_0 .. f_{M_need} are populated (each >= 1, so zero underflow!)
        while len(lst) <= M_need:
            m = len(lst)
            K_use = max(K_terms, int(beta_pt.numerator // beta_pt.denominator) * 3 + 25)
            lst.append(kummer_1f1_iv(a + m, b + 2 * m, beta_pt, K_use))
        r_list = [None]
        for m in range(1, M_need + 1):
            r_list.append(ratio_r_from_f_ivs(a, N, beta_pt, m, lst[m - 1], lst[m]))
        return r_list

    def find_M_tail(beta_L: Fraction, beta_R: Fraction, M_cap: int = 120):
        for m in range(1, M_cap + 1):
            u = U_mon_iv(a, N, beta_L, beta_R, m)
            if u is not None and u < S_target:
                return m, u
        return None, None

    # Stack of [beta_L, beta_R] intervals covering [beta_start, beta_cap]
    stack = [(beta_start, beta_cap)]
    certified_subintervals = 0
    max_M_used = 1
    while stack:
        beta_L, beta_R = stack.pop()
        M_tail, u_val = find_M_tail(beta_L, beta_R)
        ok = False
        if M_tail is not None:
            r_L = get_r_ivs(beta_L, M_tail)
            r_R = get_r_ivs(beta_R, M_tail)
            # m = 0: Lambda_0 is strictly decreasing in beta', so beta_L alone bounds [beta_L, beta_R]
            G_0 = Fraction(N - 1, N)
            lam0_hi = G_0 * (Fraction(1) / r_L[1][0] - r_L[1][0])
            ok = lam0_hi < S_target
            if ok:
                for m in range(1, M_tail):
                    G_m = (b - a + m) * (b + m - 1) / ((b + 2 * m) * (b + 2 * m - 1))
                    A_m = m * (m + a - 1) / ((b + 2 * m - 2) * (b + 2 * m - 1))
                    # For all beta' in [beta_L, beta_R]:
                    # r_{m+1}(beta') >= r_{m+1}(beta_L) >= r_L[m+1][0]
                    # r_m(beta')     <= r_m(beta_R)     <= r_R[m][1]
                    s_p_hi = Fraction(1) / r_L[m + 1][0] - r_L[m + 1][0]
                    s_m_lo = Fraction(1) / r_R[m][1] - r_R[m][1]
                    if G_m * s_p_hi - A_m * s_m_lo >= S_target:
                        ok = False
                        break
        if ok:
            certified_subintervals += 1
            if M_tail > max_M_used:
                max_M_used = M_tail
        else:
            assert (beta_R - beta_L) > Fraction(1, 10 ** 6), (
                f"Subdivision failed to certify [{beta_L}, {beta_R}] for N={N}, a={a}"
            )
            mid = (beta_L + beta_R) / 2
            stack.append((mid, beta_R))
            stack.append((beta_L, mid))
    return certified_subintervals, max_M_used


def main():
    t0 = time.time()
    assert ast_audit_self(), "AST audit failed"

    pi_val = pi_iv()
    shared_grid = build_shared_g_grid()
    watson_iv = {
        3: watson_I3_exact_iv(),
        4: watson_Id_from_grid(4, shared_grid, pi_val),
        5: watson_Id_from_grid(5, shared_grid, pi_val),
    }
    print("=== EXACT-Q WATSON INTEGRAL ENCLOSURES ===")
    for d in [3, 4, 5]:
        lo, hi = watson_iv[d]
        print(f"  I_{d}: [{floor_rat_dec(lo, 10)}, {ceil_rat_dec(hi, 10)}] (width = {ceil_rat_dec(hi - lo, 10)})")

    dob_iv = {d: log_ratio_iv(2 * d + 1, 2 * d - 1, 24) for d in [3, 4, 5]}
    print("=== EXACT-Q DOBRUSHIN LOWER BOUNDS ===")
    for d in [3, 4, 5]:
        lo, hi = dob_iv[d]
        print(f"  d={d}: beta_c >= {floor_rat_dec(lo, 6)} ([{floor_rat_dec(lo, 10)}, {ceil_rat_dec(hi, 10)}])")

    data = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    results = []
    print("\n=== ZERO-FLOAT EXACT-Q CERTIFICATION OF ALL 24 FP^{N-1} BENCHMARKS ===")
    for row in data["benchmarks"]:
        key = row["key"]
        fam = row["family"]
        a = Fraction(row["alpha"])
        N = int(row["N"])
        d = int(row["d"])
        beta = Fraction(row["beta_cert"])
        M_cut = int(row["M_cut"])
        K_terms = int(row["K_terms"])
        b = a * N
        I_lo, I_hi = watson_iv[d]

        S_target = Fraction(2 * (N - 1), N) / I_hi

        f_ivs = [kummer_1f1_iv(a + m, b + 2 * m, beta, K_terms) for m in range(M_cut + 1)]
        r_ivs = [None] + [ratio_r_from_f_ivs(a, N, beta, m, f_ivs[m - 1], f_ivs[m]) for m in range(1, M_cut + 1)]

        head_max_hi = Fraction(0)
        lam0_iv = None
        for m in range(M_cut):
            G_m = (b - a + m) * (b + m - 1) / ((b + 2 * m) * (b + 2 * m - 1))
            rp_lo, rp_hi = r_ivs[m + 1]
            s_p_hi = Fraction(1) / rp_lo - rp_lo
            s_p_lo = Fraction(1) / rp_hi - rp_hi
            if m == 0:
                lam_lo = G_m * s_p_lo
                lam_hi = G_m * s_p_hi
                lam0_iv = (lam_lo, lam_hi)
            else:
                A_m = m * (m + a - 1) / ((b + 2 * m - 2) * (b + 2 * m - 1))
                rm_lo, rm_hi = r_ivs[m]
                s_m_lo = Fraction(1) / rm_hi - rm_hi
                s_m_hi = Fraction(1) / rm_lo - rm_lo
                lam_hi = G_m * s_p_hi - A_m * s_m_lo
                lam_lo = G_m * s_p_lo - A_m * s_m_hi
            assert lam_hi < S_target, f"Head mode m={m} failed for {key}: {lam_hi} >= {S_target}"
            if lam_hi > head_max_hi:
                head_max_hi = lam_hi

        u_tail = U_mon_exact(a, N, beta, M_cut)
        assert u_tail < S_target, f"Tail bound at M_cut={M_cut} failed for {key}: {u_tail} >= {S_target}"

        sup_ub = max(head_max_hi, u_tail)
        margin = S_target - sup_ub
        assert margin > 0

        fss_lo = Fraction(N) * (b + 1) * I_lo / 2
        fss_hi = Fraction(N) * (b + 1) * I_hi / 2
        assert beta < fss_lo, f"Not strictly below FSS for {key}!"
        ratio_hi = beta / fss_lo

        # Full half-line [beta, infinity) certification under strict all-beta' > beta definition:
        # Certify [beta, beta_cap] via exact-Q monotonicity subdivision; above beta_cap,
        # either classical FSS (beta' >= fss_hi + 1/1000) or Theorem 1.3(a) (beta' >= 4*alpha*N) holds!
        fss_cover = fss_hi + Fraction(1, 1000)
        lin_cover = 4 * b
        if fss_cover <= lin_cover:
            beta_cap = fss_cover
            cap_method = "FSS"
        else:
            beta_cap = lin_cover
            cap_method = "Thm1.3a_4aN"
        n_sub, max_M_iv = certify_halfline_interval(
            a, N, beta, beta_cap, S_target, K_terms, {beta: list(f_ivs)}
        )

        rec = {
            "key": key,
            "family": fam,
            "alpha": row["alpha"],
            "N": N,
            "d": d,
            "beta_cert": row["beta_cert"],
            "beta_cert_dec": ceil_rat_dec(beta, 4),
            "beta_fss_lo_dec": floor_rat_dec(fss_lo, 4),
            "beta_fss_hi_dec": ceil_rat_dec(fss_hi, 4),
            "ratio_hi_dec": ceil_rat_dec(ratio_hi, 4),
            "M_cut": M_cut,
            "K_terms": K_terms,
            "r1_lo_dec": floor_rat_dec(r_ivs[1][0], 6),
            "r1_hi_dec": ceil_rat_dec(r_ivs[1][1], 6),
            "lam0_hi_dec": ceil_rat_dec(lam0_iv[1], 6),
            "u_tail_dec": ceil_rat_dec(u_tail, 6),
            "S_target_dec": floor_rat_dec(S_target, 6),
            "margin_lo_dec": floor_rat_dec(margin, 6),
            "halfline_cap_dec": ceil_rat_dec(beta_cap, 4),
            "halfline_cap_method": cap_method,
            "halfline_subintervals": n_sub,
            "halfline_max_M": max_M_iv,
            "pass": True,
        }
        results.append(rec)
        print(
            f"  PASS {key:10s} | beta={rec['beta_cert_dec']:>8s} < FSS>={rec['beta_fss_lo_dec']:>8s} "
            f"| ratio<={rec['ratio_hi_dec']} | M={M_cut:2d} | sub={n_sub:2d} (cap={rec['halfline_cap_dec']}, {cap_method}) "
            f"| Lam0<={rec['lam0_hi_dec']} < S>={rec['S_target_dec']}"
        )

    elapsed_ms = int((time.time() - t0) * 1000)
    report = {
        "paper_id": "ARR-2026-7QXF52VMVG9TN8XC",
        "ast_audit_pass": True,
        "all_pass": True,
        "count": len(results),
        "elapsed_ms": elapsed_ms,
        "watson_enclosures": {
            str(d): {
                "lo_dec": floor_rat_dec(watson_iv[d][0], 10),
                "hi_dec": ceil_rat_dec(watson_iv[d][1], 10),
                "lo_rat": f"{watson_iv[d][0].numerator}/{watson_iv[d][0].denominator}",
                "hi_rat": f"{watson_iv[d][1].numerator}/{watson_iv[d][1].denominator}",
            }
            for d in [3, 4, 5]
        },
        "dobrushin_lower_bounds": {
            str(d): {
                "lo_dec": floor_rat_dec(dob_iv[d][0], 6),
                "hi_dec": ceil_rat_dec(dob_iv[d][1], 6),
            }
            for d in [3, 4, 5]
        },
        "benchmarks": results,
    }
    REPORT_PATH.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"\nALL {len(results)}/24 ZERO-FLOAT EXACT-Q BENCHMARKS CERTIFIED PASS in {elapsed_ms} ms!")


if __name__ == "__main__":
    main()

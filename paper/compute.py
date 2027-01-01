#!/usr/bin/env python3
"""Exact rational verification of witnesses, sharpness bounds, and Bessel growth
for `uniformly-convex-spaces-second-index-one-hilbert`.

Hermetic: reads no manuscript, manifest, or external files. Uses exact
`fractions.Fraction` arithmetic throughout (no floating-point inequalities).
"""

# Standard Library
from fractions import Fraction as F
from itertools import product
import math
import os
import sys

# First Party: the emitter sits beside this script. Under `python3 -I` the
# script's folder is not on sys.path, so add it and retry; with no emitter at
# all, fall back to a local stand-in so the checks still run.
try:
    from ouropen_emit import Emitter
except ImportError:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    try:
        from ouropen_emit import Emitter
    except ImportError:
        Emitter = None

if Emitter is None:
    class Emitter:  # type: ignore[no-redef]
        def __init__(self) -> None:
            self.values: dict[str, tuple[object, str]] = {}

        def emit(self, key: str, val: object, tex: str | None = None, **kwargs: object) -> None:
            self.values[key] = (val, str(val) if tex is None else tex)

        def save(self) -> None:
            print(f'standalone Emitter: {len(self.values)} values computed.')


def _exact_ln2_lower() -> F:
    """Strict rational lower bound on ln(2) via alternating series for ln(1 + 1/3) + ln(1 + 1/2).

    Note: 2 = (3/2) * (4/3), so ln(2) = ln(1 + 1/2) + ln(1 + 1/3).
    For 0 < x < 1, partial sum of sum_{k=1}^{2m} (-1)^{k-1} x^k / k is a strict lower bound.
    """
    def ln1p_lower(x: F, pairs: int) -> F:
        s = F(0)
        xp = x
        for k in range(1, 2 * pairs + 1):
            term = xp / k
            s += term if k % 2 == 1 else -term
            xp *= x
        return s

    return ln1p_lower(F(1, 2), 18) + ln1p_lower(F(1, 3), 18)


def _exact_ln2_upper() -> F:
    """Strict rational upper bound on ln(2) via odd partial sums of ln(1 + 1/2) + ln(1 + 1/3)."""
    def ln1p_upper(x: F, pairs: int) -> F:
        s = F(0)
        xp = x
        for k in range(1, 2 * pairs + 2):
            term = xp / k
            s += term if k % 2 == 1 else -term
            xp *= x
        return s

    return ln1p_upper(F(1, 2), 18) + ln1p_upper(F(1, 3), 18)


def _bessel_j_enclosure(k: int, two_t: F, terms: int = 45) -> tuple[F, F]:
    """Rigorous rational enclosure [lo, hi] for J_k(2t) = sum_{m>=0} (-1)^m t^{k+2m}/(m!(k+m)!).

    For k >= 0 and t = two_t / 2 > 0 (positive t only: at t = 0 the tail vanishes and
    the strict-decrease assertion below fails), once (m+1)(k+m+1) > t^2 the alternating terms
    decrease strictly in magnitude, so consecutive partial sums bracket J_k(2t).
    For negative orders use J_{-k}(2t) = (-1)^k J_k(2t).
    """
    t = two_t / 2
    ak = abs(k)
    sign_neg = -1 if (k < 0 and ak % 2 == 1) else 1
    t2 = t * t
    term = (t ** ak) / math.factorial(ak)
    s = term
    prev_s = F(0)
    m = 0
    while m < terms or (m + 1) * (ak + m + 1) <= t2 * 2:
        m += 1
        prev_s = s
        term = -term * t2 / (m * (ak + m))
        s = s + term
    # Now terms are strictly decreasing in magnitude and alternating
    m += 1
    next_term = -term * t2 / (m * (ak + m))
    assert abs(next_term) < abs(term)
    s_next = s + next_term
    lo, hi = (s, s_next) if s <= s_next else (s_next, s)
    if sign_neg < 0:
        lo, hi = -hi, -lo
    return lo, hi


def _rat_up(val: F, digits: int) -> str:
    """Format a nonnegative Fraction rounded toward positive infinity (ceiling) to `digits` decimals."""
    scale = 10 ** digits
    num = val.numerator * scale
    den = val.denominator
    q, r = divmod(num, den)
    if r > 0:
        q += 1
    whole, frac = divmod(q, scale)
    return f'{whole}.{frac:0{digits}d}'


def _rat_down(val: F, digits: int) -> str:
    """Format a nonnegative Fraction rounded downward (floor) to `digits` decimals."""
    scale = 10 ** digits
    q = (val.numerator * scale) // val.denominator
    whole, frac = divmod(q, scale)
    return f'{whole}.{frac:0{digits}d}'


def main() -> None:
    em = Emitter()
    passed_checks: list[str] = []

    # ------------------------------------------------------------------
    # 1. Exact check of Proposition 4 on l_inf^2: 625 integer 2x2 matrices
    # ------------------------------------------------------------------
    vals = (-2, -1, 0, 1, 2)
    mats = [(a, b, c, d) for a in vals for b in vals for c in vals for d in vals]
    verts = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    for a, b, c, d in mats:
        row0_norm = abs(a) + abs(b)
        row1_norm = abs(c) + abs(d)
        op_norm = max(row0_norm, row1_norm)
        v_max = max(
            max(abs(x * (a * x + b * y)) for x, y in verts),
            max(abs(y * (c * x + d * y)) for x, y in verts),
        )
        assert v_max == op_norm
    passed_checks.append('linf2_625_matrices')

    # Parallelogram failure on l_inf^2 at e_1 = (1, 0), e_2 = (0, 1)
    e1, e2 = (1, 0), (0, 1)
    norm_inf = lambda v: max(abs(v[0]), abs(v[1]))
    lhs_para = norm_inf((e1[0] + e2[0], e1[1] + e2[1])) ** 2 + norm_inf((e1[0] - e2[0], e1[1] - e2[1])) ** 2
    rhs_para = 2 * (norm_inf(e1) ** 2 + norm_inf(e2) ** 2)
    assert lhs_para == 2 and rhs_para == 4 and lhs_para != rhs_para
    passed_checks.append('linf2_parallelogram')

    # Section 1 Python box exact witness check (verbatim assertion)
    vals = (-2, -1, 0, 1, 2)
    mats = list(product(vals, repeat=4))
    verts = ((1, 1), (1, -1), (-1, 1), (-1, -1))
    def row(p, q):
        return max(abs(p*x + q*y) for x, y in verts)
    assert all(
        row(a, b) == abs(a) + abs(b)
        and row(c, d) == abs(c) + abs(d)
        for a, b, c, d in mats
    )
    q4 = (5**4 + 1**4) // 2
    assert 37072**4 < 8814**4 * q4
    print(len(mats), q4)
    passed_checks.append('sec1_python_box')

    em.emit('linfMatCount', len(mats))
    em.emit('paraLhs', lhs_para)
    em.emit('paraRhs', rhs_para)

    # ------------------------------------------------------------------
    # 2. Theorem 3 obstruction on l_4^2 (Z = 0) and l_2^2 (+)_4 l_2^2 (Z != 0)
    # ------------------------------------------------------------------
    sos_grid = 25
    sos_checked = 0
    for i in range(sos_grid):
        for j in range(sos_grid):
            A = F(i, sos_grid - 1)
            B = F(j, sos_grid - 1)
            lhs = (A * A + B * B) ** 2 - 8 * A * B * (A - B) ** 2
            rhs = (A * A + B * B - 4 * A * B) ** 2
            assert lhs == rhs and lhs >= 0
            sos_checked += 1
    passed_checks.append('l4_sos_identity')

    # Exact fourth-power norm ratio at x = (1, -1) for T = 3I + 2J:
    x_test = (1, -1)
    y_test = (3 * x_test[0] - 2 * x_test[1], 3 * x_test[1] + 2 * x_test[0])
    dist4_num = sum(c ** 4 for c in y_test)
    dist4_den = sum(c ** 4 for c in x_test)
    dist4_lower = F(dist4_num, dist4_den)
    assert dist4_num == 626 and dist4_den == 2 and dist4_lower == 313
    passed_checks.append('l4_dist_fourth_power')

    # Strict rational upper bound on 1/sqrt(2): (70711/100000)^2 > 1/2
    inv_sqrt2_up = F(70711, 100000)
    assert inv_sqrt2_up * inv_sqrt2_up > F(1, 2)
    v_up = 3 + inv_sqrt2_up
    ratio_l4_up = F(8814, 10000)
    assert v_up ** 4 < (ratio_l4_up ** 4) * dist4_lower
    dist_l4_down = F(42061, 10000)
    assert dist_l4_down ** 4 < dist4_lower
    passed_checks.append('l4_ratio_bound')

    # Exact Z(X_4)-annihilating functional check on X_4 = l_2^2 (+)_4 l_2^2:
    # At x = ((1, 0), (0, -1)), g(u, v) = (Jv, Ju) gives gx = ((1, 0), (0, 1)) and
    # y = (3I + 2g)x = ((5, 0), (0, -1)). The support functional f_y is proportional to
    # (|u|^2 u, |v|^2 v) = (25*(5, 0), 1*(0, -1)) = (125, 0, 0, -1).
    x4 = (1, 0, 0, -1)
    def g_block(z):
        return (-z[3], z[2], -z[1], z[0])
    gx4 = g_block(x4)
    y4 = tuple(3 * x4[i] + 2 * gx4[i] for i in range(4))
    u_sq = y4[0] ** 2 + y4[1] ** 2
    v_sq = y4[2] ** 2 + y4[3] ** 2
    fy = (u_sq * y4[0], u_sq * y4[1], v_sq * y4[2], v_sq * y4[3])
    j1_x4 = (-x4[1], x4[0], 0, 0)  # (J (+) 0) x4
    j2_x4 = (0, 0, -x4[3], x4[2])  # (0 (+) J) x4
    assert sum(fy[i] * j1_x4[i] for i in range(4)) == 0
    assert sum(fy[i] * j2_x4[i] for i in range(4)) == 0
    assert sum(fy[i] * y4[i] for i in range(4)) == u_sq ** 2 + v_sq ** 2 == dist4_num
    passed_checks.append('l2_plus4_l2_annihilator')

    # Shift operator T(z_1, z_2) = (z_2, 0) on l_p^2 at p = 4: max a^{p-1}(1-a) = (p-1)^{p-1}/p^p
    p_exp = 4
    a_opt = F(p_exp - 1, p_exp)
    shift_v4 = (a_opt ** (p_exp - 1)) * (1 - a_opt)
    shift_up = F(5700, 10000)
    assert shift_v4 < shift_up ** 4
    passed_checks.append('l4_shift_bound')

    em.emit('distFourPower', int(dist4_lower))
    em.emit('distFourNum', dist4_num)
    em.emit('distL4Down', float(dist_l4_down), tex=_rat_down(dist_l4_down, 4))
    em.emit('vL4Up', float(v_up), tex=_rat_up(v_up, 4))
    em.emit('ratioL4Up', float(ratio_l4_up), tex=_rat_up(ratio_l4_up, 4))
    em.emit('shiftL4Num', shift_v4.numerator)
    em.emit('shiftL4Den', shift_v4.denominator)
    em.emit('shiftL4Up', float(shift_up), tex=_rat_up(shift_up, 4))
    em.emit('sosGridPairs', sos_checked)

    # ------------------------------------------------------------------
    # 3. Laurent / Bessel growth bound: sum_k |J_k(2t)| <= 4 + (8/ln 2) t
    # ------------------------------------------------------------------
    ln2_lo = _exact_ln2_lower()
    ln2_up = _exact_ln2_upper()
    assert F(693147, 1000000) < ln2_lo < ln2_up < F(693148, 1000000)
    slope_up = F(8) / ln2_lo
    assert slope_up < F(115416, 10000)
    passed_checks.append('ln2_slope_bound')

    t_values = (1, 2, 4, 8)
    bessel_rows = {}
    for t_int in t_values:
        t_f = F(t_int)
        K = max(25, 10 * t_int + 15)
        abs_sum_hi = F(0)
        sq_sum_lo = F(0)
        sq_sum_hi = F(0)
        for k in range(-K, K + 1):
            lo, hi = _bessel_j_enclosure(k, 2 * t_f, terms=max(35, 3 * t_int + 15))
            a_hi = max(abs(lo), abs(hi))
            a_lo = F(0) if lo <= 0 <= hi else min(abs(lo), abs(hi))
            assert a_hi <= 1
            abs_sum_hi += a_hi
            sq_sum_lo += a_lo * a_lo
            sq_sum_hi += a_hi * a_hi
        tail_term = ((2 * t_f) ** (K + 1)) / math.factorial(K + 1)
        assert 2 * t_f * 2 < (K + 2)
        tail_bound = 2 * tail_term
        assert tail_bound < F(1, 10 ** 18)
        total_abs_up = abs_sum_hi + tail_bound
        sq_sum_hi_all = sq_sum_hi + tail_bound * tail_bound
        assert sq_sum_lo <= 1 <= sq_sum_hi_all
        assert sq_sum_hi_all - sq_sum_lo < F(1, 10 ** 15)
        lean_bound_lo = 4 + F(8) * t_f / ln2_up
        lean_bound_up = 4 + slope_up * t_f
        assert total_abs_up < lean_bound_lo < lean_bound_up
        bessel_rows[t_int] = (total_abs_up, lean_bound_lo)
        passed_checks.append(f'bessel_t{t_int}')

    em.emit('besselSlopeUp', float(slope_up), tex=_rat_up(slope_up, 4))
    for t_int in t_values:
        # Table 1 compares an upward-rounded sum with a downward-rounded
        # ceiling, so each printed row is itself a valid "sum <= ceiling".
        s_up, b_lo = bessel_rows[t_int]
        assert F(_rat_up(s_up, 3)) < F(_rat_down(b_lo, 2))
        em.emit(f'besselSumT{t_int}Up', float(s_up), tex=_rat_up(s_up, 3))
        em.emit(f'besselBoundT{t_int}Lo', float(b_lo), tex=_rat_down(b_lo, 2))

    em.emit('checkCount', len(passed_checks))
    em.save()
    print(f'compute.py: {len(passed_checks)} exact rational checks passed.')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Generate the page-one graphic at 6.50 x 1.75 in and 300 DPI.

The illustrated edition scales it to 0.96 of the line width.
"""

# Standard Library
import hashlib
import json
import math
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')

# Third Party
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
WIDTH, HEIGHT = 6.50, 1.75
DPI = 300

NAVY = '#1B4F72'
TEAL = '#0F766E'
CORAL = '#B91C1C'
SLATE = '#475569'
LIGHT = '#E2E8F0'
INK = '#0F172A'


def _bessel_j(k: int, x: float) -> float:
    """Evaluate J_k(x) by power series for moderate x <= 16."""
    ak = abs(k)
    half = x / 2.0
    term = (half ** ak) / math.factorial(ak)
    total = term
    for m in range(1, 55):
        term = -term * (half * half) / (m * (ak + m))
        total += term
        if abs(term) < 1e-16:
            break
    if k < 0 and (ak % 2 == 1):
        total = -total
    return total


def main() -> None:
    plt.rcParams.update({
        'font.family': 'DejaVu Sans',
        'mathtext.fontset': 'dejavusans',
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.7,
    })
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI, facecolor='white')

    # 3 crisp panels side by side
    ax1 = fig.add_axes([0.045, 0.20, 0.255, 0.65])
    ax2 = fig.add_axes([0.380, 0.20, 0.265, 0.65])
    ax3 = fig.add_axes([0.725, 0.20, 0.255, 0.65])

    # --- Panel (a): Unit spheres in R^2 ---
    theta = np.linspace(0, 2 * np.pi, 400)
    # l_2^2 (Hilbert)
    ax1.plot(np.cos(theta), np.sin(theta), color=NAVY, lw=1.5, label=r"$\ell_2^2$ ($n'=1$)")
    # l_4^2 (UC, non-Hilbert)
    r4 = (np.abs(np.cos(theta)) ** 4 + np.abs(np.sin(theta)) ** 4) ** (-0.25)
    ax1.plot(r4 * np.cos(theta), r4 * np.sin(theta), color=TEAL, lw=1.2, ls='--',
             label=r"$\ell_4^2$ ($n'<1$)")
    # l_inf^2 (non-UC boundary)
    sq_x = [1, -1, -1, 1, 1]
    sq_y = [1, 1, -1, -1, 1]
    ax1.plot(sq_x, sq_y, color=CORAL, lw=1.0, ls=':', label=r"$\ell_\infty^2$ (Prop. 4)")
    ax1.set_aspect('equal', adjustable='box')
    ax1.set_xlim(-1.28, 1.28)
    ax1.set_ylim(-1.18, 1.18)
    ax1.set_xticks([-1, 0, 1])
    ax1.set_yticks([-1, 0, 1])
    ax1.tick_params(labelsize=7.5, length=2.5, pad=2)
    ax1.set_title('(a) Unit spheres & Prop. 4', fontsize=8.5, weight='bold', color=INK, pad=4)
    ax1.legend(loc='lower center', bbox_to_anchor=(0.5, -0.36), ncol=3,
               frameon=False, fontsize=7.0, handlelength=1.1, columnspacing=0.6,
               handletextpad=0.3)

    # --- Panel (b): Claim (C) obstruction on l_4^2 ---
    ang = np.linspace(0, np.pi / 2, 250)
    c, s = np.cos(ang), np.sin(ang)
    denom = c ** 4 + s ** 4
    # On l_4^2, |D(z)(2Jz)| = 2 |c s (s^2 - c^2)| / (c^4 + s^4)
    val = 2.0 * np.abs(c * s * (s * s - c * c)) / denom
    ax2.plot(ang * 180 / np.pi, val, color=TEAL, lw=1.5, label=r'$|j(z)(2Jz)|$')
    ax2.axhline(1.0 / math.sqrt(2.0), color=CORAL, lw=1.0, ls='--',
                label=r'$1/\sqrt{2}$')
    ax2.fill_between(ang * 180 / np.pi, 0, val, color=TEAL, alpha=0.12)
    ax2.set_xlim(0, 90)
    ax2.set_ylim(0, 0.92)
    ax2.set_xticks([0, 45, 90])
    ax2.set_xticklabels(['0°', '45°', '90°'])
    ax2.set_yticks([0, 0.5, 0.71])
    ax2.set_yticklabels(['0', '0.5', r'$1/\sqrt{2}$'])
    ax2.tick_params(labelsize=7.5, length=2.5, pad=2)
    ax2.set_xlabel(r'angle $\theta$ on $S_{\ell_4^2}$', fontsize=7.5, color=SLATE, labelpad=1)
    ax2.set_title(r'(b) Theorem 3 gap on $\ell_4^2$', fontsize=8.5, weight='bold', color=INK, pad=4)
    ax2.text(46, 0.76, r'$v/d < 0.8814$', fontsize=7.2, color=CORAL, ha='center')

    # --- Panel (c): Linear vs exponential barrier in Claim (C) ---
    ts = np.linspace(0.0, 5.0, 60)
    l1_bessel = []
    for t in ts:
        s_abs = sum(abs(_bessel_j(k, 2.0 * t)) for k in range(-32, 33))
        l1_bessel.append(s_abs)
    linear_bnd = 4.0 + (8.0 / math.log(2.0)) * ts
    exp_curve = np.exp(0.95 * ts)
    ax3.plot(ts, linear_bnd, color=NAVY, lw=1.4, ls='--', label=r'$4 + \frac{8}{\ln 2}t$')
    ax3.plot(ts, l1_bessel, color=TEAL, lw=1.5, label=r'$\sum |J_k(2t)|$')
    ax3.plot(ts, exp_curve, color=CORAL, lw=1.3, label=r'$e^{Mt}$ ($M>0$)')
    ax3.set_xlim(0, 5.0)
    ax3.set_ylim(0, 70)
    ax3.set_xticks([0, 2.5, 5])
    ax3.set_yticks([0, 30, 60])
    ax3.tick_params(labelsize=7.5, length=2.5, pad=2)
    ax3.set_xlabel(r'time $t \geq 0$', fontsize=7.5, color=SLATE, labelpad=1)
    ax3.set_title(r'(c) Growth barrier ($M \leq 0$)', fontsize=8.5, weight='bold', color=INK, pad=4)
    ax3.legend(loc='upper left', frameon=False, fontsize=6.6, handlelength=1.2,
               labelspacing=0.2, borderpad=0.2)

    for ax in (ax1, ax2, ax3):
        ax.spines['top'].set_visible(False)
        ax.spines['right'].set_visible(False)

    out = HERE / 'hero.png'
    fig.savefig(out, dpi=DPI, facecolor='white', metadata={'Software': None})
    rec = {
        'file': out.name,
        'dpi': DPI,
        'size_in': [WIDTH, HEIGHT],
        'aspect_ratio': round(WIDTH / HEIGHT, 3),
        'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    }
    (HERE / 'hero.out').write_text(json.dumps(rec, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()

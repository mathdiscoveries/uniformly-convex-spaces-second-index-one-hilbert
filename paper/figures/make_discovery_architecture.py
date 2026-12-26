#!/usr/bin/env python3
"""Generate the discovery and proof architecture figure (300 DPI)."""

# Standard Library
import hashlib
import json
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')

# Third Party
import matplotlib.patches as patches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
WIDTH, HEIGHT = 6.50, 2.96
DPI = 300
BODY, HEAD = 7.4, 8.4
INK, MUTED = '#1E293B', '#475569'
EDGE, FILL, BAND = '#475569', '#F8FAFC', '#E2E8F0'

ROWS = [
    ('(i) What was proved (KLMM Problem 10.5 in UC / US classes)', [
        ('Theorems 1 & 2', [r'UC or US real Banach, $\dim X \geq 2$,',
                            r"$n'(X)=1 \Rightarrow X$ is Hilbert"]),
        ('Theorem 3', [r'UC + smooth, isometry $g$, $v=d$ at',
                       r'$3I \pm (g-g^{-1}) \Rightarrow g-g^{-1} \in Z$']),
        ('Proposition 4', [r"$\ell_\infty^2$ has $n=n'=1$, not Hilbert;",
                           r'general Problem 10.5 stays open']),
    ]),
    ('(ii) How AI systems found and verified it', [
        ('Route 1 (Iterative)', ['Iterative rank-one lifting',
                           r'$Z(X)x = \ker j(x)$ + conn. of $S_X$']),
        ('Route 2 (Blind)', ['Ekeland on $\\overline{Gx_0}$ + Duhamel',
                             r'+ Laurent bound (in Lean 4)']),
        ('Pure Lean 4', ['4 of 4 main claims exact;',
                         '0 external hypotheses, 231 decls']),
    ]),
    ('(iii) Formalized proof chain (written proofs; Lean 4 status: Section 5)', [
        ('Smooth + Orbits', [r'Rank-one test $\Rightarrow$ smooth,',
                             r'$M_x = \ker j(x)$, $\overline{Gx_0}=S_X$']),
        ('Theorem 3 Barrier', [r'Duhamel $\Rightarrow e^{tM} \leq \|\exp(tA)\|$',
                               r'$\leq 4 + (8/\ln 2)t \Rightarrow M \leq 0$']),
        ('Hilbert + Duality', [r'$j(u)(v)=j(v)(u)$ gives inner product;',
                               r"US $\Rightarrow X^*$ UC, $n'(X^*)=n'(X)$"]),
    ]),
]


def main() -> None:
    plt.rcParams.update({'mathtext.fontset': 'dejavusans'})
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=DPI)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, HEIGHT)
    ax.axis('off')
    left, gap, pad = 0.04, 0.20, 0.08
    card_w = (WIDTH - 2 * left - 2 * gap) / 3
    card_h, band_h, step = 0.55, 0.21, 0.91
    y = HEIGHT - 0.04
    texts, worst = [], 0.0
    for title, cards in ROWS:
        ax.add_patch(patches.Rectangle((left, y - band_h), WIDTH - 2 * left,
                                       band_h, fc=BAND, ec='none'))
        ax.text(left + pad, y - band_h / 2, title, fontsize=HEAD,
                weight='bold', color=INK, va='center')
        top = y - band_h - 0.05
        for k, (head, lines) in enumerate(cards):
            x = left + k * (card_w + gap)
            ax.add_patch(patches.Rectangle((x, top - card_h), card_w, card_h,
                                           fc=FILL, ec=EDGE, lw=0.8))
            ax.text(x + pad, top - 0.05, head, fontsize=HEAD - 0.5,
                    weight='bold', color=INK, va='top')
            for j, line in enumerate(lines):
                item = ax.text(x + pad, top - 0.22 - 0.17 * j, line,
                               fontsize=BODY, color=INK, va='top')
                texts.append((item, x + card_w))
            if k:
                ax.annotate('', xy=(x - 0.03, top - card_h / 2),
                            xytext=(x - gap + 0.03, top - card_h / 2),
                            arrowprops={'arrowstyle': '-|>', 'lw': 1.0,
                                        'color': MUTED})
        y -= step
    ax.text(left, 0.10, 'Open: general KLMM Problem 10.5 stays open. '
            'No human mathematician has yet refereed the proof.',
            fontsize=BODY, color=MUTED, va='center')
    fig.canvas.draw()
    for item, right in texts:
        box = item.get_window_extent().transformed(ax.transData.inverted())
        worst = max(worst, box.x1 - right)
    out = HERE / 'discovery_architecture.png'
    fig.savefig(out, dpi=DPI, facecolor='white', metadata={'Software': None})
    rec = {
        'file': out.name,
        'dpi': DPI,
        'size_in': [WIDTH, HEIGHT],
        'min_font_pt': BODY,
        'max_card_overflow_in': round(max(worst, 0.0), 4),
        'sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    }
    (HERE / 'discovery_architecture.out').write_text(
        json.dumps(rec, indent=2, sort_keys=True) + '\n')


if __name__ == '__main__':
    main()

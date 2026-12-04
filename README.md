# Uniformly convex or uniformly smooth real Banach spaces with second numerical index one are Hilbert

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/uniformly-convex-spaces-second-index-one-hilbert
- **Repository:** https://github.com/mathdiscoveries/uniformly-convex-spaces-second-index-one-hilbert
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **S. K. Kim, H. J. Lee, M. Martín, and J. Merí**, *"On a second numerical index for Banach spaces"* (`https://arxiv.org/abs/1604.06198`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). definitions of v, Z(X), n(X), n'(X) (pp. 1-2, including n'=n when Z={0}); Example 2.2 (n(l_inf^2) = 1...
- **Miguel Martín, Javier Merí, and Ángel Rodríguez-Palacios**, *"Finite-dimensional Banach spaces with numerical index zero"* (`https://doi.org/10.1512/iumj.2004.53.2447`) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). finite-dimensional spaces with n(X) = 0 and Corollary 2.7 (dim Z(X) <= d(d-1)/2 with equality exactly for...

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

# Frozen statement: uniformly-convex-spaces-second-index-one-hilbert (P1)

Frozen 2026-12-01 (07:3xZ) by the pod manager. Changes go through the pod
manager and are logged at the foot of this file. Byte-for-byte source:
`source-statement.md` = `shadow/KLMM-RC-object/statement.md` (d01d8d8,
sha256 046abbc4...). The mathematics below is that statement; this file adds
the edges, the printed question and the scope line, nothing else.

## Definitions (KLMM = Kim, Lee, Martin, Meri, arXiv:1604.06198v1)

All Banach spaces are real. S_X, B_X are the unit sphere and ball; L(X) the
bounded operators with the operator norm.

- Pi(X) = {(x, x*) in S_X x S_X* : x*(x) = 1}, the states.
- v(T) = sup{ |x*(Tx)| : (x, x*) in Pi(X) }, the numerical radius.
- Z(X) = { T in L(X) : v(T) = 0 }; dist is the operator-norm distance.
- n(X) = inf{ v(T)/|T| : T != 0 }.
- n'(X) = inf{ v(T)/dist(T, Z(X)) : T in L(X), T not in Z(X) }.
  Always v(T) <= dist(T, Z(X)), so n'(X) = 1 iff v(T) = dist(T, Z(X)) for
  every T in L(X); and n'(X) >= n(X).
- Uniformly convex: for every eps in (0, 2] there is delta > 0 such that
  |u| <= 1, |v| <= 1, |u - v| >= eps give |(u + v)/2| <= 1 - delta.
- Uniformly smooth: the norm is uniformly Frechet differentiable on S_X.
- Smooth: every x in S_X has exactly one x* with (x, x*) in Pi(X).

## Theorem (claims A to D)

- **(A)** Let X be uniformly convex, dim X >= 2, n'(X) = 1. Then X is a
  Hilbert space. Neither smoothness of X nor n(X) = 0 is assumed.
- **(B)** Let X be uniformly smooth, dim X >= 2, n'(X) = 1. Then X is a
  Hilbert space.
- **(C)** Let X be uniformly convex and smooth and g a surjective linear
  isometry of X. If v(T) = dist(T, Z(X)) for both T = 3I + g - g^{-1} and
  T = 3I + g^{-1} - g, then g - g^{-1} is in Z(X).
- **(D)** In (A), uniform convexity cannot be deleted without adding
  n(X) = 0: X = l_inf^2 has n'(X) = 1 and is not a Hilbert space. **Cited**
  from KLMM Example 2.2 (n(l_inf^2) = 1, hence Z = 0 and n' = n = 1), not
  newly proved.

## Edges and converse (cited, not part of the claim)

- dim X = 1: Z(X) = {0}, n(X) = n'(X) = 1, and X is trivially an inner
  product space; excluded by dim X >= 2 so that "Hilbert" is not vacuous and
  the l_inf^2 boundary is the relevant one.
- Converse: every real Hilbert space of dimension >= 2 has n(X) = 0 and
  n'(X) = 1 (KLMM Theorem 3.3). So within the uniformly convex class and
  within the uniformly smooth class, n'(X) = 1 holds exactly for Hilbert
  spaces.
- Real L_p(0,1), 1 < p < infinity, p != 2: uniformly convex, uniformly smooth
  and almost transitive, not Hilbert. The hypothesis that fails is
  n'(X) = 1: Z(L_p) = 0 in the real case, so n'(L_p) = n(L_p) < 1. To be
  checked by the pod, not quoted.

## Printed question

KLMM arXiv:1604.06198v1, Problem 10.5, verbatim (read by the pod manager in
`discover/round2/falsify-FA/sources/klmm-v1.txt`, line 2089): "Are Hilbert
spaces the unique Banach spaces with numerical index zero and second
numerical index one?" Same text as Problem 9.5 of the 2017 revision
(`klmm-rev2017.txt`, line 2154).

## Scope (strict)

Answers Problem 10.5 affirmatively inside the class of uniformly convex real
spaces and inside the class of uniformly smooth real spaces, any dimension
>= 2, without assuming n(X) = 0. Problem 10.5 in full generality stays **open**. The
l_inf^2 boundary (D) appears in every text that states (A).

## Proof of record

`proof.md` = `shadow/KLMM-RC/results.md` (d01d8d8, never changed);
`repairs.md` = `shadow/KLMM-RC/polish-addendum-20261201T0647Z.md` (017201d,
five non-blocking clarifications, no hypothesis or conclusion changed).
Hashes in `SHA256SUMS`.

## Change log

- 2026-12-01 07:3xZ: frozen (pod manager), cbf26c3.
- 2026-12-01 07:4xZ: removed two sentences that described the proof's route
  in the edges and scope sections, so the file can go to a statement-only blind seat unsteered. The
  claims, definitions, edges and scope are unchanged; the route notes moved
  to plan.md. No seat had read cbf26c3's text.

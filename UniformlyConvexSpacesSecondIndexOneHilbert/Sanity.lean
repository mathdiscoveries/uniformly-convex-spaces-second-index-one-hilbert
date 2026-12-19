/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Hilbert
public import UniformlyConvexSpacesSecondIndexOneHilbert.ReadingCalls
public import UniformlyConvexSpacesSecondIndexOneHilbert.Main
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Tests of the Spec definitions, and a hypothesis-satisfiability witness for each Spec theorem.

Definition tests on the real line, as in the finite-dimensional KLMM 10.5 library: `v(T) = |T 1|`,
`Z(ℝ) = {0}`, `n(ℝ) = n'(ℝ) = 1`. Reading-call equivalences and planted mutants live in
`ReadingCalls.lean`.

Hypothesis satisfiability: the Euclidean plane `ℓ₂²` is complete, uniformly convex, smooth and
uniformly smooth, has rank 2 and `n' = 1`, and `v(T) = dist(T, Z)` for every operator `T`, so it
meets every hypothesis of claims A, B and C. `claimA_nonvacuous`, `claimB_nonvacuous` and
`claimC_nonvacuous` are each claim's hypothesis-satisfiability witness (every binder, existentially).
Claim D has no hypotheses. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

open scoped InnerProductSpace

/-! ### `IsState` -/

theorem isState_real_one : IsState (1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨norm_one, ContinuousLinearMap.norm_id, rfl⟩

theorem not_isState_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : StrongDual ℝ X) : ¬ IsState (0 : X) f := by
  intro h
  have h1 := h.1
  rw [norm_zero] at h1
  exact zero_ne_one h1

/-- Unit norms with pairing `-1` are not a state. -/
theorem not_isState_neg_one : ¬ IsState (-1 : ℝ) (ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 : (-1 : ℝ) = 1 := h.2.2
  norm_num at h1

/-- Pairing one without unit norms is not a state. -/
theorem not_isState_rescaled :
    ¬ IsState (2 : ℝ) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
  intro h
  have h1 := h.1
  norm_num at h1

/-! ### `numericalRadius` -/

/-- On the real line the numerical radius is the absolute value of the slope. -/
theorem numericalRadius_real (T : ℝ →L[ℝ] ℝ) : numericalRadius T = |T 1| := by
  refine le_antisymm (numericalRadius_le_of (abs_nonneg _) fun x f h => ?_) ?_
  · have hx : |x| = 1 := h.1
    have hf := f.le_opNorm (T x)
    rw [h.2.1, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hf
    rwa [real_apply T x, abs_mul, hx, one_mul, ← real_apply T x] at hf
  · have e := le_numericalRadius T isState_real_one
    rwa [ContinuousLinearMap.id_apply] at e

theorem numericalRadius_real_id : numericalRadius (ContinuousLinearMap.id ℝ ℝ) = 1 := by
  rw [numericalRadius_real, ContinuousLinearMap.id_apply, abs_one]

theorem numericalRadius_mulI : numericalRadius mulI = 0 := mulI_mem_skewHermitian

theorem numericalRadius_id_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] : numericalRadius (ContinuousLinearMap.id ℝ X) ≠ 0 := by
  rw [numericalRadius_id]
  exact one_ne_zero

/-- The numerical radius is not the operator norm. -/
theorem numericalRadius_mulI_ne_norm : numericalRadius mulI ≠ ‖mulI‖ := by
  rw [numericalRadius_mulI, norm_mulI]
  exact zero_ne_one

/-! ### `skewHermitian` -/

theorem skewHermitian_real : skewHermitian ℝ = {0} := by
  ext T
  rw [Set.mem_singleton_iff, real_eq_zero_iff, ← abs_eq_zero, ← numericalRadius_real]
  rfl

theorem mulI_mem_skewHermitian' : mulI ∈ skewHermitian ℂ := mulI_mem_skewHermitian

theorem id_notMem_skewHermitian_complex : ContinuousLinearMap.id ℝ ℂ ∉ skewHermitian ℂ :=
  id_notMem_skewHermitian

/-! ### `numericalIndex` -/

/-- The dimension-one edge: `n(ℝ) = 1`. -/
theorem numericalIndex_real : numericalIndex ℝ = 1 := by
  have hs : {r : ℝ | ∃ T : ℝ →L[ℝ] ℝ, ‖T‖ = 1 ∧ r = numericalRadius T} = {1} := by
    ext r
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨T, hT, rfl⟩
      rw [numericalRadius_real, ← norm_real, hT]
    · rintro rfl
      exact ⟨ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.norm_id,
        numericalRadius_real_id.symm⟩
  rw [numericalIndex, hs, csInf_singleton]

theorem numericalIndex_real_ne_zero : numericalIndex ℝ ≠ 0 := by
  rw [numericalIndex_real]
  exact one_ne_zero

theorem numericalIndex_complex' : numericalIndex ℂ = 0 := numericalIndex_complex

/-! ### `secondNumericalIndex` -/

/-- On the real line `v(T) = dist(T, Z(ℝ))` for every `T`. -/
theorem numericalRadius_eq_infDist_real (T : ℝ →L[ℝ] ℝ) :
    numericalRadius T = Metric.infDist T (skewHermitian ℝ) := by
  rw [skewHermitian_real, Metric.infDist_singleton, dist_zero_right, numericalRadius_real,
    norm_real]

theorem secondNumericalIndex_real : secondNumericalIndex ℝ = 1 :=
  secondNumericalIndex_eq_one_iff.mpr numericalRadius_eq_infDist_real

/-! ### `NormFromInnerProduct` -/

theorem normFromInnerProduct_of_inner (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NormFromInnerProduct E :=
  ⟨innerₗ E, fun x y => by
    simp only [innerₗ_apply_apply]
    exact real_inner_comm y x, fun x => by
    simp only [innerₗ_apply_apply]
    exact (real_inner_self_eq_norm_sq x).symm⟩

theorem normFromInnerProduct_complex : NormFromInnerProduct ℂ :=
  normFromInnerProduct_of_inner ℂ

/-- The sup norm on the plane does not come from an inner product. -/
theorem not_normFromInnerProduct_sup : ¬ NormFromInnerProduct (ℝ × ℝ) := by
  rintro ⟨B, -, hn⟩
  have h1 := hn ((1, 0) + (0, 1))
  have h2 := hn ((1, 0) - (0, 1))
  have h3 := hn (1, 0)
  have h4 := hn (0, 1)
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  have n1 : ‖((1 : ℝ), (0 : ℝ)) + (0, 1)‖ = 1 := by
    show max ‖(1 : ℝ) + 0‖ ‖(0 : ℝ) + 1‖ = 1
    rw [add_zero, zero_add, norm_one, max_self]
  have n2 : ‖((1 : ℝ), (0 : ℝ)) - (0, 1)‖ = 1 := by
    show max ‖(1 : ℝ) - 0‖ ‖(0 : ℝ) - 1‖ = 1
    rw [sub_zero, zero_sub, norm_neg, norm_one, max_self]
  have n3 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by
    show max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1
    rw [norm_one, norm_zero]
    exact max_eq_left zero_le_one
  have n4 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by
    show max ‖(0 : ℝ)‖ ‖(1 : ℝ)‖ = 1
    rw [norm_one, norm_zero]
    exact max_eq_right zero_le_one
  rw [n1] at h1
  rw [n2] at h2
  rw [n3] at h3
  rw [n4] at h4
  linarith

/-- On the zero space no operator is outside `Z`, so the infimum is over the empty set. -/
theorem secondNumericalIndex_punit : secondNumericalIndex PUnit = 0 := by
  have hs : {r : ℝ | ∃ T : PUnit →L[ℝ] PUnit, T ∉ skewHermitian PUnit ∧
      r = numericalRadius T / Metric.infDist T (skewHermitian PUnit)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun r ⟨T, hT, _⟩ => hT ?_
    rw [Subsingleton.elim T 0]
    exact zero_mem_skewHermitian
  rw [secondNumericalIndex, hs, Real.sInf_empty]

theorem secondNumericalIndex_punit_ne_one : secondNumericalIndex PUnit ≠ 1 := by
  rw [secondNumericalIndex_punit]
  exact zero_ne_one

/-! ### Reading call: uniform smoothness -/

/-- The skeleton's modulus-of-smoothness form, `ρ(t) / t → 0`. -/
def UniformlySmoothModulus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ‖x‖ = 1 → ‖y‖ ≤ δ → ‖x + y‖ + ‖x - y‖ ≤ 2 + ε * ‖y‖

/-- Uniform Fréchet differentiability of the norm on the sphere gives the modulus form. -/
theorem UniformlySmooth.modulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : UniformlySmooth X) : UniformlySmoothModulus X := by
  obtain ⟨D, hD⟩ := h
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hD (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  have h1 := hb x y hx hy
  have h2 := hb x (-y) hx (by rwa [norm_neg])
  rw [norm_neg, map_neg, ← sub_eq_add_neg, sub_neg_eq_add] at h2
  rw [abs_le] at h1 h2
  rw [hx] at h1 h2
  nlinarith [h1.2, h2.2]

/-! ### Real Hilbert spaces: smooth and uniformly smooth -/

section Hilbert

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem smooth_of_inner [CompleteSpace H] : Smooth H := fun x hx =>
  ⟨innerSL ℝ x, isState_inner hx, fun f hf => ContinuousLinearMap.ext fun z => by
    rw [state_apply_eq_inner hf z, innerSL_apply_apply]⟩

theorem uniformlySmooth_of_inner : UniformlySmooth H := by
  refine ⟨fun x => innerSL ℝ x, fun ε hε => ⟨min ε (1 / 2), lt_min hε (by norm_num), ?_⟩⟩
  intro x y hx hy
  have hyε : ‖y‖ ≤ ε := hy.trans (min_le_left _ _)
  have hy2 : ‖y‖ ≤ 1 / 2 := hy.trans (min_le_right _ _)
  rw [innerSL_apply_apply, hx]
  have ha : ‖x + y‖ ^ 2 = 1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, hx]
    ring
  have ht : |⟪x, y⟫_ℝ| ≤ ‖y‖ := by
    have e := abs_real_inner_le_norm x y
    rwa [hx, one_mul] at e
  rw [abs_le] at ht
  have ha0 := norm_nonneg (x + y)
  have hs0 := norm_nonneg y
  have hb : 0 < 1 + ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by nlinarith
  have hc : 0 < 1 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2 := by nlinarith
  have hup : ‖x + y‖ ≤ 1 + ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (⟪x, y⟫_ℝ + ‖y‖ ^ 2)]
  have hsq : (1 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2) ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (neg_le_iff_add_nonneg.mp ht.1),
      mul_nonneg (sq_nonneg ‖y‖) (neg_le_iff_add_nonneg.mp ht.1),
      mul_nonneg (sq_nonneg ‖y‖) (sub_nonneg.mpr hy2)]
  have hlo : 1 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2 ≤ ‖x + y‖ := by nlinarith
  have hss : ‖y‖ ^ 2 ≤ ε * ‖y‖ := by nlinarith
  rw [abs_le]
  constructor <;> linarith

end Hilbert

/-! ### Hypothesis-satisfiability witnesses: the Euclidean plane -/

/-- The Euclidean plane `ℓ₂²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

instance : Nontrivial E2 :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; norm_num)

theorem secondNumericalIndex_E2 : secondNumericalIndex E2 = 1 := secondNumericalIndex_of_inner

/-- Claim A's hypotheses on `X` hold for `ℓ₂²`: complete, uniformly convex, rank `≥ 2`,
`n' = 1`. -/
theorem claimA_hypotheses_E2 :
    CompleteSpace E2 ∧ UniformConvexSpace E2 ∧ 2 ≤ Module.rank ℝ E2 ∧
      secondNumericalIndex E2 = 1 :=
  ⟨inferInstance, inferInstance,
    by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; simp,
    secondNumericalIndex_E2⟩

/-- Claim B's hypotheses on `X` hold for `ℓ₂²`: complete, uniformly smooth, rank `≥ 2`,
`n' = 1`. -/
theorem claimB_hypotheses_E2 :
    CompleteSpace E2 ∧ UniformlySmooth E2 ∧ 2 ≤ Module.rank ℝ E2 ∧
      secondNumericalIndex E2 = 1 :=
  ⟨inferInstance, uniformlySmooth_of_inner E2, claimA_hypotheses_E2.2.2.1, secondNumericalIndex_E2⟩

/-- Claim C's non-vacuity proposition (every binder of `claimC`), witnessed by `ℓ₂²` with
`g = id`: `ℓ₂²` is complete, uniformly convex and smooth, and `v(T) = dist(T, Z)` for every `T`. -/
theorem claimC_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : UniformConvexSpace X) (_ : Smooth X) (g : X ≃ₗᵢ[ℝ] X)
      (_ : ∀ T ∈ ({(3 : ℝ) • ContinuousLinearMap.id ℝ X + ((g : X →L[ℝ] X) - g.symm),
        (3 : ℝ) • ContinuousLinearMap.id ℝ X + ((g.symm : X →L[ℝ] X) - g)} : Set (X →L[ℝ] X)),
        numericalRadius T = Metric.infDist T (skewHermitian X)), True :=
  ⟨E2, inferInstance, inferInstance, inferInstance, inferInstance, smooth_of_inner E2,
    LinearIsometryEquiv.refl ℝ E2, fun T _ => numericalRadius_eq_infDist_of_inner T, trivial⟩

/-- Claim C's hypotheses hold for `ℓ₂²` and every surjective linear isometry `g`. -/
theorem claimC_hypotheses_E2 :
    CompleteSpace E2 ∧ UniformConvexSpace E2 ∧ Smooth E2 ∧
      ∀ g : E2 ≃ₗᵢ[ℝ] E2, ∀ T ∈ ({(3 : ℝ) • ContinuousLinearMap.id ℝ E2 +
        ((g : E2 →L[ℝ] E2) - g.symm), (3 : ℝ) • ContinuousLinearMap.id ℝ E2 +
        ((g.symm : E2 →L[ℝ] E2) - g)} : Set (E2 →L[ℝ] E2)),
        numericalRadius T = Metric.infDist T (skewHermitian E2) :=
  ⟨inferInstance, inferInstance, smooth_of_inner E2,
    fun _ T _ => numericalRadius_eq_infDist_of_inner T⟩

/-- Claim A's non-vacuity proposition (every binder of `claimA`), witnessed by `ℓ₂²`. -/
theorem claimA_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : UniformConvexSpace X) (_ : 2 ≤ Module.rank ℝ X) (_ : secondNumericalIndex X = 1),
      True :=
  ⟨E2, inferInstance, inferInstance, inferInstance, inferInstance, claimA_hypotheses_E2.2.2.1,
    secondNumericalIndex_E2, trivial⟩

/-- Claim B's non-vacuity proposition (every binder of `claimB`), witnessed by `ℓ₂²`. -/
theorem claimB_nonvacuous :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : UniformlySmooth X) (_ : 2 ≤ Module.rank ℝ X) (_ : secondNumericalIndex X = 1), True :=
  ⟨E2, inferInstance, inferInstance, inferInstance, uniformlySmooth_of_inner E2,
    claimA_hypotheses_E2.2.2.1, secondNumericalIndex_E2, trivial⟩

theorem normFromInnerProduct_E2 : NormFromInnerProduct E2 := normFromInnerProduct_of_inner E2

/-! ### `ℓ∞²` negative tests for `Smooth`, `UniformlySmooth`, `NormFromInnerProduct` -/

/-- `ℓ∞²` is not smooth: at `(1, 1)` both coordinate functionals are states. -/
theorem not_smooth_linf : ¬ Smooth (Fin 2 → ℝ) := by
  intro h
  have hs : ∀ i : Fin 2, IsState (fun _ => (1 : ℝ)) (ContinuousLinearMap.proj i) :=
    fun i => ⟨norm_one_linf, norm_proj_linf i, rfl⟩
  obtain ⟨f, -, hf⟩ := h _ norm_one_linf
  have e : (ContinuousLinearMap.proj 0 : StrongDual ℝ (Fin 2 → ℝ)) ![1, 0] =
      (ContinuousLinearMap.proj 1 : StrongDual ℝ (Fin 2 → ℝ)) ![1, 0] := by
    rw [hf _ (hs 0), hf _ (hs 1)]
  simp at e

/-- `ℓ∞²` is not uniformly smooth: the norm has a corner at `(1, 1)` along `(1, 0)`. -/
theorem not_uniformlySmooth_linf : ¬ UniformlySmooth (Fin 2 → ℝ) := by
  rintro ⟨D, hD⟩
  obtain ⟨δ, hδ, h⟩ := hD (1 / 4) (by norm_num)
  set s := min δ (1 / 2) with hs
  have hs0 : 0 < s := lt_min hδ (by norm_num)
  have hsδ : s ≤ δ := min_le_left _ _
  set x : Fin 2 → ℝ := fun _ => 1 with hxdef
  set e : Fin 2 → ℝ := ![1, 0] with hedef
  have he : ‖e‖ ≤ 1 := by
    rw [norm_fin2]
    simp [e]
  have hy : ∀ t : ℝ, |t| = s → ‖t • e‖ ≤ s := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs, ht]
    nlinarith [norm_nonneg e]
  have hp : ‖s • e‖ ≤ s := hy s (abs_of_pos hs0)
  have hm : ‖(-s) • e‖ ≤ s := hy (-s) (by rw [abs_neg, abs_of_pos hs0])
  have h1 := h x (s • e) norm_one_linf (hp.trans hsδ)
  have h2 := h x ((-s) • e) norm_one_linf (hm.trans hsδ)
  rw [map_smul, smul_eq_mul, norm_one_linf] at h1 h2
  have l1 : 1 + s ≤ ‖x + s • e‖ := by
    have c0 : (x + s • e) 0 = 1 + s := by simp [x, e]
    have := norm_le_pi_norm (x + s • e) 0
    rw [c0, Real.norm_eq_abs] at this
    linarith [le_abs_self (1 + s)]
  have l2 : 1 ≤ ‖x + (-s) • e‖ := by
    have c1 : (x + (-s) • e) 1 = 1 := by simp [x, e]
    have := norm_le_pi_norm (x + (-s) • e) 1
    rwa [c1, norm_one] at this
  rw [abs_le] at h1 h2
  nlinarith [h1.2, h2.2]

/-- The `ℓ∞²` half of claim D's "not Hilbert": the sup norm on `Fin 2 → ℝ` does not come from an
inner product. -/
theorem not_normFromInnerProduct_linf : ¬ NormFromInnerProduct (Fin 2 → ℝ) := by
  rintro ⟨B, -, hn⟩
  have h1 := hn (![1, 0] + ![0, 1])
  have h2 := hn (![1, 0] - ![0, 1])
  have h3 := hn ![1, 0]
  have h4 := hn ![0, 1]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h1 h2
  rw [norm_fin2] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  linarith

end UniformlyConvexSpacesSecondIndexOneHilbert

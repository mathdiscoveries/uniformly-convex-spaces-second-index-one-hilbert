/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Basic
public import UniformlyConvexSpacesSecondIndexOneHilbert.UCTools
public import UniformlyConvexSpacesSecondIndexOneHilbert.USDual
public import UniformlyConvexSpacesSecondIndexOneHilbert.MilmanPettis
public import UniformlyConvexSpacesSecondIndexOneHilbert.DualIndex
public import UniformlyConvexSpacesSecondIndexOneHilbert.ClaimA
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Claim (B) reduced to claim (A) by duality. Under the hypotheses
of (B), including completeness, rank at least two and second index one, `X*` is
uniformly convex (`USDual`) and complete, hence reflexive
(`MilmanPettis`); then `X` is reflexive, since a nonzero functional on `X**` vanishing on the
closed subspace `J_X X` would be `J_{X*} f` with `f = 0`. Corollary 6.4 of KLMM (`DualIndex`)
gives `n'(X*) = n'(X) = 1`, and `dim X* ≥ 2`. Claim (A) makes the norm of `X*` an inner-product
norm, and Fréchet–Riesz on `X*` pulls an inner product back to `X` along `x ↦ J_X x`. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A closed subspace that misses a point is annihilated by a functional that does not vanish
at the point. -/
theorem exists_dual_ne_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Submodule ℝ E} (hp : IsClosed (p : Set E)) {x : E} (hx : x ∉ p) :
    ∃ f : StrongDual ℝ E, f x ≠ 0 ∧ ∀ y ∈ p, f y = 0 := by
  obtain ⟨f, u, hfx, hfp⟩ := geometric_hahn_banach_point_closed p.convex hp hx
  have hu : u < 0 := by simpa using hfp 0 p.zero_mem
  refine ⟨f, (hfx.trans hu).ne, fun y hy => ?_⟩
  by_contra hne
  have h := hfp (((u - 1) / f y) • y) (p.smul_mem _ hy)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h
  linarith

/-- If `X*` is reflexive and `X` is complete, then `X` is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_dual [CompleteSpace X]
    (h : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ X))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  intro F
  by_contra hF
  set J := NormedSpace.inclusionInDoubleDual ℝ X with hJdef
  have hiso : Isometry J :=
    AddMonoidHomClass.isometry_of_norm J (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map
  let p := LinearMap.range (J : X →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X))
  have hp : IsClosed (p : Set (StrongDual ℝ (StrongDual ℝ X))) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
    exact hiso.isClosedEmbedding.isClosed_range
  obtain ⟨Φ, hΦF, hΦ⟩ := exists_dual_ne_zero_of_notMem
      (E := StrongDual ℝ (StrongDual ℝ X)) hp fun hmem => by
    obtain ⟨y, hy⟩ :=
      (LinearMap.mem_range (f := (J : X →ₗ[ℝ] StrongDual ℝ (StrongDual ℝ X)))).1 hmem
    exact hF ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := h Φ
  have hf : f = 0 := ContinuousLinearMap.ext fun x => by
    have hx := hΦ _ (LinearMap.mem_range_self _ x)
    simpa [hJdef] using hx
  exact hΦF (by rw [hf, map_zero, zero_apply])

/-- If `dim X ≥ 2` then `dim X* ≥ 2`: two independent vectors are separated by two
continuous functionals, each vanishing at one of them and not the other. -/
theorem two_le_rank_dual (h : 2 ≤ Module.rank ℝ X) : 2 ≤ Module.rank ℝ (StrongDual ℝ X) := by
  obtain ⟨v, hv⟩ := (Module.le_rank_iff (n := 2)).1
    (show ((2 : ℕ) : Cardinal) ≤ Module.rank ℝ X by exact_mod_cast h)
  have hv' : LinearIndependent ℝ ![v 0, v 1] := by
    convert hv using 1
    ext i
    fin_cases i <;> rfl
  have hpair := LinearIndependent.pair_iff.1 hv'
  have h1 : v 1 ∉ ℝ ∙ v 0 := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    have e := hpair a (-1) (by rw [ha, neg_one_smul, add_neg_cancel])
    norm_num at e
  have h0 : v 0 ∉ ℝ ∙ v 1 := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hmem
    have e := hpair (-1) a (by rw [ha, neg_one_smul, neg_add_cancel])
    norm_num at e
  obtain ⟨f, hf1, hf0⟩ := exists_dual_ne_zero_of_notMem
    (Submodule.closed_of_finiteDimensional (ℝ ∙ v 0)) h1
  obtain ⟨g, hg0, hg1⟩ := exists_dual_ne_zero_of_notMem
    (Submodule.closed_of_finiteDimensional (ℝ ∙ v 1)) h0
  have hf0' : f (v 0) = 0 := hf0 _ (Submodule.mem_span_singleton_self _)
  have hg1' : g (v 1) = 0 := hg1 _ (Submodule.mem_span_singleton_self _)
  have hfg : LinearIndependent ℝ ![f, g] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have e0 := congrArg (fun k : StrongDual ℝ X => k (v 0)) hst
    have e1 := congrArg (fun k : StrongDual ℝ X => k (v 1)) hst
    simp only [add_apply, smul_apply, smul_eq_mul, hf0', hg1', zero_apply, mul_zero, zero_add,
      add_zero] at e0 e1
    exact ⟨(mul_eq_zero.1 e1).resolve_right hf1, (mul_eq_zero.1 e0).resolve_right hg0⟩
  have h2 := (Module.le_rank_iff (n := 2)).2 ⟨![f, g], hfg⟩
  exact_mod_cast h2

/-- If the norm of `X*` comes from an inner product, so does the norm of `X`. The parallelogram
law makes `X*` an inner product space (`InnerProductSpace.ofNorm`, a local instance), complete;
Fréchet–Riesz gives each `x` a representative `φ x ∈ X*` of `J_X x` with `‖φ x‖ = ‖x‖`, and
`(x, y) ↦ ⟪φ x, φ y⟫` is the required form. Neither completeness nor reflexivity of `X` is
needed. -/
theorem normFromInnerProduct_of_dual (h : NormFromInnerProduct (StrongDual ℝ X)) :
    NormFromInnerProduct X := by
  obtain ⟨B, -, hB⟩ := h
  have hJn : ∀ x : X, ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ :=
    (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map
  have hpar : ∀ f g : StrongDual ℝ X,
      ‖f + g‖ * ‖f + g‖ + ‖f - g‖ * ‖f - g‖ = 2 * (‖f‖ * ‖f‖ + ‖g‖ * ‖g‖) := by
    intro f g
    simp only [← sq, hB, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    ring
  let : InnerProductSpace ℝ (StrongDual ℝ X) := InnerProductSpace.ofNorm ℝ hpar
  -- The scalar action of the local instance differs syntactically from the default one on
  -- `StrongDual ℝ X`; restate the two smul rules with the default action (true by defeq).
  have hsl : ∀ (c : ℝ) (f g : StrongDual ℝ X), inner ℝ (c • f) g = c * inner ℝ f g :=
    fun c f g => real_inner_smul_left f g c
  have hsr : ∀ (c : ℝ) (f g : StrongDual ℝ X), inner ℝ f (c • g) = c * inner ℝ f g :=
    fun c f g => real_inner_smul_right f g c
  have hrep : ∀ x : X, ∃ w : StrongDual ℝ X,
      (∀ k : StrongDual ℝ X, inner ℝ w k = k x) ∧ ‖w‖ = ‖x‖ := by
    intro x
    obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℝ (StrongDual ℝ X)).surjective
      (NormedSpace.inclusionInDoubleDual ℝ X x)
    refine ⟨w, fun k => ?_, ?_⟩
    · have e := congrArg (fun Φ : StrongDual ℝ (StrongDual ℝ X) => Φ k) hw
      simpa using e
    · rw [← hJn x, ← hw]
      exact ((InnerProductSpace.toDual ℝ (StrongDual ℝ X)).norm_map w).symm
  choose φ hφ hφn using hrep
  have hadd : ∀ x y, φ (x + y) = φ x + φ y := fun x y =>
    ext_inner_right ℝ fun k => by rw [hφ, inner_add_left, hφ, hφ, map_add]
  have hsmul : ∀ (c : ℝ) x, φ (c • x) = c • φ x := fun c x =>
    ext_inner_right ℝ fun k => by rw [hφ, hsl, hφ, map_smul, smul_eq_mul]
  refine ⟨LinearMap.mk₂ ℝ (fun x y => inner ℝ (φ x) (φ y))
    (fun x y z => by simp only [hadd, inner_add_left])
    (fun c x y => by simp only [hsmul, hsl, smul_eq_mul])
    (fun x y z => by simp only [hadd, inner_add_right])
    (fun c x y => by simp only [hsmul, hsr, smul_eq_mul]), fun x y => ?_,
    fun x => ?_⟩
  · simp only [LinearMap.mk₂_apply]
    exact real_inner_comm _ _
  · simp only [LinearMap.mk₂_apply]
    rw [real_inner_self_eq_norm_sq, hφn]

/-- Claim (B) from claim (A): a uniformly smooth real Banach space with `dim X ≥ 2` and
`n'(X) = 1` has an inner-product norm, given (A) for uniformly convex Banach spaces in the same
universe. -/
theorem claimB_of_claimA
    (hA : ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [UniformConvexSpace Y], 2 ≤ Module.rank ℝ Y → secondNumericalIndex Y = 1 →
      NormFromInnerProduct Y)
    [CompleteSpace X] (hus : UniformlySmooth X) (hdim : 2 ≤ Module.rank ℝ X)
    (h : secondNumericalIndex X = 1) : NormFromInnerProduct X := by
  have : UniformConvexSpace (StrongDual ℝ X) := uniformConvexSpace_dual_of_uniformlySmooth hus
  have hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    surjective_inclusionInDoubleDual_of_dual
      (inclusionInDoubleDual_surjective (Y := StrongDual ℝ X))
  have hidx : secondNumericalIndex (StrongDual ℝ X) = 1 :=
    (secondNumericalIndex_dual hJ).trans h
  exact normFromInnerProduct_of_dual (hA (StrongDual ℝ X) (two_le_rank_dual hdim) hidx)

/-- **Claim (B).** A complete uniformly smooth space with `dim X ≥ 2` and `n'(X) = 1` has its
norm from an inner product. -/
theorem claimB_holds [CompleteSpace X] (hus : UniformlySmooth X) (hdim : 2 ≤ Module.rank ℝ X)
    (h : secondNumericalIndex X = 1) : NormFromInnerProduct X :=
  claimB_of_claimA (fun Y _ _ _ _ hdimY hY => claimA_holds (X := Y) hdimY hY) hus hdim h

end UniformlyConvexSpacesSecondIndexOneHilbert

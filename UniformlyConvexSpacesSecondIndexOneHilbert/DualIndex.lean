/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! KLMM (arXiv:1604.06198v1) Corollary 6.4, proved: for a reflexive real normed space `X`,
the transpose `T ↦ T*` is an isometric bijection `L(X) → L(X*)` that preserves the numerical
radius, so it maps `Z(X)` onto `Z(X*)`, and `n(X*) = n(X)` and `n'(X*) = n'(X)`.
Reflexive means `NormedSpace.inclusionInDoubleDual ℝ X` is surjective. -/

@[expose] public noncomputable section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

open Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The transpose `T* f = f ∘ T`. -/
def transpose : (X →L[ℝ] X) →L[ℝ] (StrongDual ℝ X →L[ℝ] StrongDual ℝ X) :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip

@[simp] theorem transpose_apply (T : X →L[ℝ] X) (f : StrongDual ℝ X) (x : X) :
    transpose T f x = f (T x) :=
  rfl

theorem norm_transpose (T : X →L[ℝ] X) : ‖transpose T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    calc ‖transpose T f‖ = ‖f.comp T‖ := rfl
      _ ≤ ‖f‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖T‖ * ‖f‖ := mul_comm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (transpose T)) fun x => ?_
    refine NormedSpace.norm_le_dual_bound ℝ _ (by positivity) fun f => ?_
    calc ‖f (T x)‖ = ‖transpose T f x‖ := rfl
      _ ≤ ‖transpose T f‖ * ‖x‖ := (transpose T f).le_opNorm x
      _ ≤ ‖transpose T‖ * ‖f‖ * ‖x‖ := by
          gcongr
          exact (transpose T).le_opNorm f
      _ = ‖transpose T‖ * ‖x‖ * ‖f‖ := by ring

/-- The transpose as a linear isometry. -/
def transposeLi : (X →L[ℝ] X) →ₗᵢ[ℝ] (StrongDual ℝ X →L[ℝ] StrongDual ℝ X) :=
  { (transpose : (X →L[ℝ] X) →L[ℝ] _).toLinearMap with norm_map' := norm_transpose }

/-- The transpose preserves the numerical radius when `X` is reflexive: the states of `X*`
are exactly the pairs `(f, x̂)` with `(x, f)` a state of `X`. -/
theorem numericalRadius_transpose
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (T : X →L[ℝ] X) :
    numericalRadius (transpose T) = numericalRadius T := by
  have hn : ∀ x : X, ‖NormedSpace.inclusionInDoubleDual ℝ X x‖ = ‖x‖ :=
    (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).norm_map
  unfold numericalRadius
  congr 1
  ext r
  constructor
  · rintro ⟨f, Φ, ⟨hf, hΦ, hΦf⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hJ Φ
    exact ⟨x, f, ⟨(hn x).symm.trans hΦ, hf, hΦf⟩, rfl⟩
  · rintro ⟨x, f, ⟨hx, hf, hfx⟩, rfl⟩
    exact ⟨f, NormedSpace.inclusionInDoubleDual ℝ X x, ⟨hf, (hn x).trans hx, hfx⟩, rfl⟩

/-- For reflexive `X`, every operator on `X*` is a transpose. -/
theorem transpose_surjective
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    Function.Surjective (transpose : (X →L[ℝ] X) → _) := by
  intro S
  let J := LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ) hJ
  let T : X →L[ℝ] X :=
    (J.symm : StrongDual ℝ (StrongDual ℝ X) →L[ℝ] X).comp
      ((transpose S).comp (NormedSpace.inclusionInDoubleDual ℝ X))
  refine ⟨T, ?_⟩
  ext f x
  have h : NormedSpace.inclusionInDoubleDual ℝ X (T x) =
      transpose S (NormedSpace.inclusionInDoubleDual ℝ X x) :=
    J.apply_symm_apply _
  exact congrArg (fun Φ : StrongDual ℝ (StrongDual ℝ X) => Φ f) h

/-- `Z(X*)` is the image of `Z(X)` under the transpose. -/
theorem skewHermitian_dual_eq_image
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    skewHermitian (StrongDual ℝ X) = transpose '' skewHermitian X := by
  ext S
  constructor
  · intro hS
    obtain ⟨T, rfl⟩ := transpose_surjective hJ S
    exact ⟨T, (numericalRadius_transpose hJ T).symm.trans hS, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    exact (numericalRadius_transpose hJ T).trans hT

theorem infDist_transpose
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (T : X →L[ℝ] X) :
    infDist (transpose T) (skewHermitian (StrongDual ℝ X)) = infDist T (skewHermitian X) := by
  rw [skewHermitian_dual_eq_image hJ]
  exact infDist_image (transposeLi (X := X)).isometry

theorem transpose_mem_skewHermitian_iff
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) (T : X →L[ℝ] X) :
    transpose T ∈ skewHermitian (StrongDual ℝ X) ↔ T ∈ skewHermitian X := by
  show numericalRadius (transpose T) = 0 ↔ numericalRadius T = 0
  rw [numericalRadius_transpose hJ T]

/-- KLMM Corollary 6.4: `n'(X*) = n'(X)` for reflexive `X`. -/
theorem secondNumericalIndex_dual
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    secondNumericalIndex (StrongDual ℝ X) = secondNumericalIndex X := by
  unfold secondNumericalIndex
  congr 1
  ext r
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨T, rfl⟩ := transpose_surjective hJ S
    refine ⟨T, fun hT => hS ((transpose_mem_skewHermitian_iff hJ T).2 hT), ?_⟩
    rw [numericalRadius_transpose hJ, infDist_transpose hJ]
  · rintro ⟨T, hT, rfl⟩
    refine ⟨transpose T, fun hS => hT ((transpose_mem_skewHermitian_iff hJ T).1 hS), ?_⟩
    rw [numericalRadius_transpose hJ, infDist_transpose hJ]

/-- `n(X*) = n(X)` for reflexive `X`. -/
theorem numericalIndex_dual
    (hJ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)) :
    numericalIndex (StrongDual ℝ X) = numericalIndex X := by
  unfold numericalIndex
  congr 1
  ext r
  constructor
  · rintro ⟨S, hS, rfl⟩
    obtain ⟨T, rfl⟩ := transpose_surjective hJ S
    exact ⟨T, (norm_transpose T).symm.trans hS, numericalRadius_transpose hJ T⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨transpose T, (norm_transpose T).trans hT, (numericalRadius_transpose hJ T).symm⟩

end UniformlyConvexSpacesSecondIndexOneHilbert

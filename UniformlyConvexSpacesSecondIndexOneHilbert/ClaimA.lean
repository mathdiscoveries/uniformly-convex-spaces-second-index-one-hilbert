/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Basic
public import UniformlyConvexSpacesSecondIndexOneHilbert.Support
public import UniformlyConvexSpacesSecondIndexOneHilbert.Orbit
public import UniformlyConvexSpacesSecondIndexOneHilbert.ClaimC
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Sequences

/-! Claim (A): a complete uniformly convex space `X` with `dim X ≥ 2` and `n'(X) = 1` carries a
symmetric bilinear form `B` with `‖x‖ ^ 2 = B x x`, proved via symmetry of the support pairing
on dense isometry orbits.

Let `j x` be the unique state functional at a unit vector `x` (`Support.lean`). For every
surjective linear isometry `g`, claim (C) and fact 1 give `g - g⁻¹ ∈ Z(X)`, so
`j x (g x) = j x (g⁻¹ x)`. Uniqueness gives `j (g x) = j x ∘ g⁻¹`, hence `j u v = j v u` on the
orbit of a unit vector `x`, and there `‖j u - j v‖ ≤ ‖u - v‖` since the orbit is dense in the unit
sphere (`Orbit.lean`). Orbit points `u_n → v` make `j u_n` Cauchy; its limit is a state at `v`, so
it is `j v`, and the symmetry passes to the whole sphere. Then `B u v = ‖u‖ j (u / ‖u‖) v` is
symmetric, linear in `v` and hence in `u`, with `B u u = ‖u‖ ^ 2`. The dimension hypothesis is
not needed. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Filter Topology

/-! ### A norming functional at every point -/

/-- A norming functional at `x`: norm at most one and value `‖x‖` at `x`. At a unit vector of a
complete uniformly convex space with `n'(X) = 1` this is the unique state functional. -/
noncomputable def normingDual (x : X) : StrongDual ℝ X :=
  Classical.choose (exists_dual_le_one x)

theorem norm_normingDual_le (x : X) : ‖normingDual x‖ ≤ 1 :=
  (Classical.choose_spec (exists_dual_le_one x)).1

theorem normingDual_apply_self (x : X) : normingDual x x = ‖x‖ :=
  (Classical.choose_spec (exists_dual_le_one x)).2

theorem isState_normingDual {x : X} (hx : ‖x‖ = 1) : IsState x (normingDual x) := by
  refine ⟨hx, le_antisymm (norm_normingDual_le x) ?_, by rw [normingDual_apply_self, hx]⟩
  have e := (normingDual x).le_opNorm x
  rwa [normingDual_apply_self, hx, norm_one, mul_one] at e

/-- A state moved by a surjective linear isometry `g`: `(g x, f ∘ g⁻¹)`. -/
theorem isState_comp_symm {x : X} {f : StrongDual ℝ X} (hf : IsState x f) (g : X ≃ₗᵢ[ℝ] X) :
    IsState (g x) (f.comp (g.symm : X →L[ℝ] X)) := by
  have hval : (f.comp (g.symm : X →L[ℝ] X)) (g x) = 1 := by
    show f (g.symm (g x)) = 1
    rw [LinearIsometryEquiv.symm_apply_apply, hf.2.2]
  refine ⟨by rw [LinearIsometryEquiv.norm_map, hf.1], le_antisymm ?_ ?_, hval⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    show ‖f (g.symm z)‖ ≤ 1 * ‖z‖
    have e := f.le_opNorm (g.symm z)
    rwa [hf.2.1, LinearIsometryEquiv.norm_map] at e
  · have e := (f.comp (g.symm : X →L[ℝ] X)).le_opNorm (g x)
    rwa [hval, LinearIsometryEquiv.norm_map, hf.1, mul_one, norm_one] at e

/-- `‖‖u‖⁻¹ • u‖ = 1` for `u ≠ 0`. -/
theorem norm_inv_norm_smul_self {u : X} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

/-- `f v = ‖v‖ f (v / ‖v‖)` for `v ≠ 0`. -/
theorem apply_eq_norm_mul_apply_normalize (f : StrongDual ℝ X) {v : X} (hv : v ≠ 0) :
    f v = ‖v‖ * f (‖v‖⁻¹ • v) := by
  rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

/-! ### The inner product -/

/-- The candidate inner product `B u v = ‖u‖ j (u / ‖u‖) v`, which is `0` at `u = 0`. -/
noncomputable def supportPairing (u v : X) : ℝ :=
  ‖u‖ * normingDual (‖u‖⁻¹ • u) v

theorem supportPairing_zero_left (v : X) : supportPairing (0 : X) v = 0 := by
  rw [supportPairing, norm_zero, zero_mul]

theorem supportPairing_zero_right (u : X) : supportPairing u (0 : X) = 0 := by
  rw [supportPairing, map_zero, mul_zero]

theorem supportPairing_add_right (u v w : X) :
    supportPairing u (v + w) = supportPairing u v + supportPairing u w := by
  rw [supportPairing, supportPairing, supportPairing, map_add, mul_add]

theorem supportPairing_smul_right (c : ℝ) (u v : X) :
    supportPairing u (c • v) = c • supportPairing u v := by
  simp only [supportPairing, map_smul, smul_eq_mul]
  ring

theorem supportPairing_self (u : X) : supportPairing u u = ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [supportPairing_zero_left, norm_zero, sq, mul_zero]
  rw [supportPairing, apply_eq_norm_mul_apply_normalize _ hu, normingDual_apply_self,
    norm_inv_norm_smul_self hu]
  ring

section Complete

variable [CompleteSpace X] [UniformConvexSpace X]

/-! ### Symmetry of the support pairing -/

theorem normingDual_eq_of_isState (h : secondNumericalIndex X = 1) {x : X}
    {f : StrongDual ℝ X} (hf : IsState x f) : normingDual x = f :=
  state_eq_of_secondNumericalIndex_eq_one h (isState_normingDual hf.1) hf

/-- Claim (C) with fact 1: `j x (g x) = j x (g⁻¹ x)` for every surjective linear isometry `g`. -/
theorem normingDual_apply_isometry_eq_symm (h : secondNumericalIndex X = 1)
    (g : X ≃ₗᵢ[ℝ] X) {x : X} (hx : ‖x‖ = 1) :
    normingDual x (g x) = normingDual x (g.symm x) := by
  have hZ := claimC_holds (smooth_of_secondNumericalIndex_eq_one h) g
    (fun T _ => numericalRadius_eq_infDist_of_eq_one h T)
  have e := state_apply_eq_zero_of_mem_skewHermitian (isState_normingDual hx) hZ
  rw [sub_apply, map_sub, sub_eq_zero] at e
  exact e

/-- Uniqueness of the support: `j (g x) = j x ∘ g⁻¹`. -/
theorem normingDual_isometry_apply (h : secondNumericalIndex X = 1) (g : X ≃ₗᵢ[ℝ] X)
    {x : X} (hx : ‖x‖ = 1) :
    normingDual (g x) = (normingDual x).comp (g.symm : X →L[ℝ] X) :=
  normingDual_eq_of_isState h (isState_comp_symm (isState_normingDual hx) g)

/-- On the orbit of a unit vector, `j u v = j v u`. -/
theorem normingDual_orbit_comm (h : secondNumericalIndex X = 1) {x : X} (hx : ‖x‖ = 1)
    (g k : X ≃ₗᵢ[ℝ] X) : normingDual (g x) (k x) = normingDual (k x) (g x) := by
  rw [normingDual_isometry_apply h g hx, normingDual_isometry_apply h k hx]
  show normingDual x (g.symm (k x)) = normingDual x (k.symm (g x))
  have e := normingDual_apply_isometry_eq_symm h (k.trans g.symm) hx
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm] at e
  exact e

/-- On the orbit of a unit vector, `‖j u - j v‖ ≤ ‖u - v‖`: the orbit is dense in the sphere and
`(j u - j v) w = j w (u - v)` for `w` in the orbit. -/
theorem norm_normingDual_sub_le (h : secondNumericalIndex X = 1) {x : X} (hx : ‖x‖ = 1)
    (g k : X ≃ₗᵢ[ℝ] X) : ‖normingDual (g x) - normingDual (k x)‖ ≤ ‖g x - k x‖ := by
  have hO : ∀ m : X ≃ₗᵢ[ℝ] X,
      |(normingDual (g x) - normingDual (k x)) (m x)| ≤ ‖g x - k x‖ := by
    intro m
    rw [sub_apply, normingDual_orbit_comm h hx g m,
      normingDual_orbit_comm h hx k m, ← map_sub (normingDual (m x))]
    exact abs_apply_le_norm_of_norm_eq_one
      (isState_normingDual (by rw [LinearIsometryEquiv.norm_map, hx])).2.1 _
  have hclosed : IsClosed {z : X |
      |(normingDual (g x) - normingDual (k x)) z| ≤ ‖g x - k x‖} :=
    isClosed_le (continuous_abs.comp (ContinuousLinearMap.continuous _)) continuous_const
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun w hw => ?_
  rw [Real.norm_eq_abs]
  exact closure_minimal (by rintro _ ⟨m, rfl⟩; exact hO m) hclosed
    (mem_closure_isometry_orbit h hx hw)

/-- The support pairing is symmetric on the unit sphere: `j u v = j v u`. -/
theorem normingDual_comm (h : secondNumericalIndex X = 1) {u v : X} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : normingDual u v = normingDual v u := by
  obtain ⟨y, hyO, hyv⟩ := mem_closure_iff_seq_limit.mp (mem_closure_isometry_orbit h hu hv)
  have hyO' : ∀ n, ∃ g : X ≃ₗᵢ[ℝ] X, g u = y n := hyO
  choose g hg using hyO'
  have hyn : ∀ n, ‖y n‖ = 1 := fun n => by rw [← hg n, LinearIsometryEquiv.norm_map, hu]
  -- `j (y n)` is Cauchy.
  have hcauchy : CauchySeq fun n => normingDual (y n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hyv.cauchySeq ε hε
    refine ⟨N, fun n hn => ?_⟩
    show dist (normingDual (y n)) (normingDual (y N)) < ε
    have e := hN n hn
    rw [dist_eq_norm, ← hg n, ← hg N] at e ⊢
    exact (norm_normingDual_sub_le h hu (g n) (g N)).trans_lt e
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Its limit `φ` is a state at `v`, hence `j v`.
  have hnorm : ‖φ‖ = 1 := by
    have e : Tendsto (fun n => ‖normingDual (y n)‖) atTop (𝓝 ‖φ‖) := hφ.norm
    have c : ∀ n, (1 : ℝ) = ‖normingDual (y n)‖ := fun n =>
      (isState_normingDual (hyn n)).2.1.symm
    exact tendsto_nhds_unique e (tendsto_const_nhds.congr c)
  have happ : ∀ {a : ℕ → StrongDual ℝ X} {b : ℕ → X} {a₀ : StrongDual ℝ X} {b₀ : X},
      Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) →
      Tendsto (fun n => a n (b n)) atTop (𝓝 (a₀ b₀)) := fun ha hb =>
    ((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp (ha.prodMk_nhds hb)
  have hval : φ v = 1 := by
    have e : Tendsto (fun n => normingDual (y n) (y n)) atTop (𝓝 (φ v)) := happ hφ hyv
    have c : ∀ n, (1 : ℝ) = normingDual (y n) (y n) := fun n => by
      rw [normingDual_apply_self, hyn n]
    exact tendsto_nhds_unique e (tendsto_const_nhds.congr c)
  have hφv : normingDual v = φ := normingDual_eq_of_isState h ⟨hv, hnorm, hval⟩
  -- Pass to the limit in `j u (y n) = j (y n) u`.
  have h1 : Tendsto (fun n => normingDual u (y n)) atTop (𝓝 (normingDual u v)) :=
    ((normingDual u).continuous.tendsto v).comp hyv
  have h2 : Tendsto (fun n => normingDual (y n) u) atTop (𝓝 (normingDual v u)) := by
    rw [hφv]
    exact happ hφ tendsto_const_nhds
  have hc : ∀ n, normingDual u (y n) = normingDual (y n) u := fun n => by
    have e : normingDual u (g n u) = normingDual (g n u) u :=
      normingDual_orbit_comm h hu (LinearIsometryEquiv.refl ℝ X) (g n)
    rwa [hg n] at e
  exact tendsto_nhds_unique (h1.congr hc) h2

/-! ### Symmetry and bilinearity of the pairing -/

theorem supportPairing_comm (h : secondNumericalIndex X = 1) (u v : X) :
    supportPairing u v = supportPairing v u := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [supportPairing_zero_left, supportPairing_zero_right]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [supportPairing_zero_left, supportPairing_zero_right]
  rw [supportPairing, supportPairing, apply_eq_norm_mul_apply_normalize _ hv,
    apply_eq_norm_mul_apply_normalize _ hu,
    normingDual_comm h (norm_inv_norm_smul_self hu) (norm_inv_norm_smul_self hv)]
  ring

theorem supportPairing_add_left (h : secondNumericalIndex X = 1) (u v w : X) :
    supportPairing (u + v) w = supportPairing u w + supportPairing v w := by
  rw [supportPairing_comm h (u + v), supportPairing_add_right, supportPairing_comm h w u,
    supportPairing_comm h w v]

theorem supportPairing_smul_left (h : secondNumericalIndex X = 1) (c : ℝ) (u v : X) :
    supportPairing (c • u) v = c • supportPairing u v := by
  rw [supportPairing_comm h (c • u), supportPairing_smul_right, supportPairing_comm h v u]

end Complete

/-- **Claim (A).** A complete uniformly convex space with `dim X ≥ 2` and `n'(X) = 1` has its
norm from an inner product. The dimension hypothesis is not needed. -/
theorem claimA_holds [CompleteSpace X] [UniformConvexSpace X] (_hdim : 2 ≤ Module.rank ℝ X)
    (h : secondNumericalIndex X = 1) : NormFromInnerProduct X :=
  ⟨LinearMap.mk₂ ℝ supportPairing (supportPairing_add_left h) (supportPairing_smul_left h)
      supportPairing_add_right supportPairing_smul_right,
    fun x y => supportPairing_comm h x y, fun x => (supportPairing_self x).symm⟩

end UniformlyConvexSpacesSecondIndexOneHilbert

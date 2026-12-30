/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UniformlyConvexSpacesSecondIndexOneHilbert.Support
public import UniformlyConvexSpacesSecondIndexOneHilbert.Iso
public import UniformlyConvexSpacesSecondIndexOneHilbert.Ekeland
public import UniformlyConvexSpacesSecondIndexOneHilbert.UCTools
public import Mathlib.Topology.Order.LeftRightNhds

/-! Every unit vector has a dense isometry orbit in the unit sphere. Let `K` be the closure of the orbit of a
unit vector `x₀` under the surjective linear isometries of a complete uniformly convex space `X`
with `n'(X) = 1`. Then `K` is closed, lies in the unit sphere and is invariant under every
surjective linear isometry, in particular under `-1` and under `e^S` for `S ∈ Z(X)`.
For a unit functional `f` and
`η > 0`, Ekeland's principle gives `x ∈ K` with `f z ≤ f x + η ‖z - x‖` on `K`. Testing with
`z = e^{tS} x` for small `t > 0` gives `|f (S x)| ≤ η ‖S x‖` for `S ∈ Z(X)`, hence
`|f| ≤ η ‖·‖` on the kernel of the state at `x`, so `1 = ‖f‖ ≤ |f x| + 2 η`. Choosing the sign
of `x` and letting `η → 0` with `f` a state at a unit vector `y`, the uniform convexity estimate
puts `y` in `K`. -/

public section

namespace UniformlyConvexSpacesSecondIndexOneHilbert

/-- If `a ≤ b + t C` for every `t` in `(0, t₀)`, then `a ≤ b`. -/
theorem le_of_forall_pos_lt_le_add_mul {a b C t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t, 0 < t → t < t₀ → a ≤ b + t * C) : a ≤ b := by
  have hlim : Filter.Tendsto (fun t : ℝ => b + t * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds b) := by
    have e : Filter.Tendsto (fun t : ℝ => b + t * C) (nhds 0) (nhds (b + 0 * C)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    rw [zero_mul, add_zero] at e
    exact e.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht using h t ht.1 ht.2

section Orbit

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x₀ : X}

theorem self_mem_closure_isometry_orbit (x₀ : X) :
    x₀ ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀) :=
  subset_closure ⟨LinearIsometryEquiv.refl ℝ X, rfl⟩

/-- The orbit closure lies in the sphere through `x₀`. -/
theorem norm_eq_of_mem_closure_isometry_orbit {x : X}
    (hx : x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀)) : ‖x‖ = ‖x₀‖ := by
  have hsub : closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀) ⊆ {z : X | ‖z‖ = ‖x₀‖} :=
    closure_minimal (by rintro _ ⟨g, rfl⟩; exact g.norm_map x₀)
      (isClosed_eq continuous_norm continuous_const)
  exact hsub hx

/-- The orbit closure is invariant under every surjective linear isometry. -/
theorem apply_mem_closure_isometry_orbit (g : X ≃ₗᵢ[ℝ] X) {x : X}
    (hx : x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀)) :
    g x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀) := by
  refine closure_mono ?_ (image_closure_subset_closure_image g.continuous ⟨x, hx, rfl⟩)
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨k.trans g, LinearIsometryEquiv.trans_apply k g x₀⟩

/-- The orbit closure is symmetric. -/
theorem neg_mem_closure_isometry_orbit {x : X}
    (hx : x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀)) :
    -x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀) := by
  have e := apply_mem_closure_isometry_orbit (LinearIsometryEquiv.neg ℝ) hx
  simpa using e

/-- The orbit closure is invariant under `e^S` for `S ∈ Z(X)`. -/
theorem exp_apply_mem_closure_isometry_orbit [CompleteSpace X] {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) {x : X}
    (hx : x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀)) :
    NormedSpace.exp S x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀) := by
  have e := apply_mem_closure_isometry_orbit (expIso hS) hx
  rwa [expIso_apply] at e

end Orbit

section Ekeland

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem abs_apply_le_norm_of_norm_eq_one {f : StrongDual ℝ X} (hf : ‖f‖ = 1) (v : X) :
    |f v| ≤ ‖v‖ := by
  have e := f.le_opNorm v
  rwa [hf, one_mul, Real.norm_eq_abs] at e

/-- First-order test at an Ekeland point: if `x` is a unit vector of a set `K` stable under
`e^S` for `S ∈ Z(X)` and `f z ≤ f x + η ‖z - x‖` on `K`, then `f (S x) ≤ η ‖S x‖` for
`S ∈ Z(X)`. Compare `z = e^{tS} x = x + t S x + O(t²)` and let `t → 0⁺`. -/
theorem apply_le_of_ekeland [CompleteSpace X] {K : Set X}
    (hK : ∀ S ∈ skewHermitian X, ∀ z ∈ K, NormedSpace.exp S z ∈ K)
    {f : StrongDual ℝ X} (hf : ‖f‖ = 1) {η : ℝ} (hη : 0 ≤ η) {x : X} (hx : ‖x‖ = 1)
    (hxK : x ∈ K) (hmax : ∀ z ∈ K, f z ≤ f x + η * ‖z - x‖) {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) : f (S x) ≤ η * ‖S x‖ := by
  refine le_of_forall_pos_lt_le_add_mul (t₀ := 1 / (‖S‖ + 1)) (C := (1 + η) * ‖S‖ ^ 2)
    (by positivity) fun t ht ht' => ?_
  have hts : ‖t • S‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [lt_div_iff₀ (by positivity)] at ht'
    nlinarith [norm_nonneg S]
  obtain ⟨R, hRdef⟩ : ∃ R : X →L[ℝ] X, R = NormedSpace.exp (t • S) - 1 - t • S := ⟨_, rfl⟩
  have hR : ‖R‖ ≤ t ^ 2 * ‖S‖ ^ 2 := by
    have e := norm_exp_sub_one_sub_le (t • S) hts
    rwa [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, ← hRdef] at e
  have hRx : ‖R x‖ ≤ t ^ 2 * ‖S‖ ^ 2 := by
    have e := R.le_opNorm x
    rw [hx, mul_one] at e
    exact e.trans hR
  have e : NormedSpace.exp (t • S) x = x + (t • S x + R x) := by
    rw [hRdef, sub_apply, sub_apply, one_apply_eq_self, smul_apply]
    abel
  have hz := hmax _ (hK _ (smul_mem_skewHermitian t hS) x hxK)
  rw [e, add_sub_cancel_left, map_add, map_add, map_smul, smul_eq_mul] at hz
  have h1 : ‖t • S x + R x‖ ≤ t * ‖S x‖ + ‖R x‖ := by
    have e' := norm_add_le (t • S x) (R x)
    rwa [norm_smul, Real.norm_of_nonneg ht.le] at e'
  have h2 := mul_le_mul_of_nonneg_left h1 hη
  have h3 := mul_le_mul_of_nonneg_left hRx (by linarith : (0 : ℝ) ≤ 1 + η)
  have h4 := neg_abs_le (f (R x))
  have h5 := abs_apply_le_norm_of_norm_eq_one hf (R x)
  have key : t * f (S x) ≤ t * (η * ‖S x‖ + t * ((1 + η) * ‖S‖ ^ 2)) := by linarith
  exact le_of_mul_le_mul_left key ht

/-- Two-sided form of `apply_le_of_ekeland`: `|f (S x)| ≤ η ‖S x‖` for `S ∈ Z(X)`. -/
theorem abs_apply_le_of_ekeland [CompleteSpace X] {K : Set X}
    (hK : ∀ S ∈ skewHermitian X, ∀ z ∈ K, NormedSpace.exp S z ∈ K)
    {f : StrongDual ℝ X} (hf : ‖f‖ = 1) {η : ℝ} (hη : 0 ≤ η) {x : X} (hx : ‖x‖ = 1)
    (hxK : x ∈ K) (hmax : ∀ z ∈ K, f z ≤ f x + η * ‖z - x‖) {S : X →L[ℝ] X}
    (hS : S ∈ skewHermitian X) : |f (S x)| ≤ η * ‖S x‖ := by
  have h1 := apply_le_of_ekeland hK hf hη hx hxK hmax hS
  have hS' : -S ∈ skewHermitian X := by
    have e := smul_mem_skewHermitian (-1 : ℝ) hS
    rwa [neg_one_smul] at e
  have h2 := apply_le_of_ekeland hK hf hη hx hxK hmax hS'
  rw [neg_apply, map_neg, norm_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

variable [CompleteSpace X] [UniformConvexSpace X]

/-- If `|f (S x)| ≤ η ‖S x‖` for every `S ∈ Z(X)` at a unit vector `x`, then a unit functional
`f` has `1 ≤ |f x| + 2 η`: the bound extends to the kernel of the state at `x`, and every `v`
is `j v • x` plus a vector of that kernel of norm at most `2 ‖v‖`. -/
theorem one_le_abs_apply_add_of_skew (h : secondNumericalIndex X = 1) {x : X} (hx : ‖x‖ = 1)
    {f : StrongDual ℝ X} (hf : ‖f‖ = 1) {η : ℝ} (hη : 0 ≤ η)
    (hS : ∀ S ∈ skewHermitian X, |f (S x)| ≤ η * ‖S x‖) : 1 ≤ |f x| + 2 * η := by
  obtain ⟨j, hj, hjx⟩ := exists_dual_eq_one x (by rw [hx]; exact one_ne_zero)
  rw [hx] at hjx
  have hst : IsState x j := ⟨hx, hj, hjx⟩
  have hclosed : IsClosed {v : X | |f v| ≤ η * ‖v‖} :=
    isClosed_le (continuous_abs.comp f.continuous) (continuous_const.mul continuous_norm)
  have hker : ∀ w, j w = 0 → |f w| ≤ η * ‖w‖ := by
    intro w hw
    refine closure_minimal ?_ hclosed (mem_closure_of_state h hst hw)
    rintro _ ⟨S, hS', rfl⟩
    exact hS S hS'
  have hbound : ∀ v, ‖f v‖ ≤ (|f x| + 2 * η) * ‖v‖ := by
    intro v
    have hjv := abs_apply_le_norm_of_norm_eq_one hj v
    have hw : j (v - j v • x) = 0 := by
      rw [map_sub, map_smul, hjx, smul_eq_mul, mul_one, sub_self]
    have hwn : ‖v - j v • x‖ ≤ 2 * ‖v‖ := by
      have e := norm_sub_le v (j v • x)
      rw [norm_smul, hx, mul_one, Real.norm_eq_abs] at e
      linarith
    have hfw := hker _ hw
    have e : f v = f (v - j v • x) + j v * f x := by
      rw [map_sub, map_smul, smul_eq_mul]
      ring
    rw [Real.norm_eq_abs, e]
    have h1 := abs_add_le (f (v - j v • x)) (j v * f x)
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hjv (abs_nonneg (f x))
    have h3 := mul_le_mul_of_nonneg_left hwn hη
    linarith
  have e := ContinuousLinearMap.opNorm_le_bound f
    (add_nonneg (abs_nonneg _) (by linarith)) hbound
  linarith

/-- Step 2 of the dense-orbit argument: for a unit functional `f` and `η > 0` the orbit closure
of a unit vector contains a point `x` with `1 - 2 η ≤ f x`. -/
theorem exists_mem_closure_isometry_orbit_apply_ge (h : secondNumericalIndex X = 1) {x₀ : X}
    (hx₀ : ‖x₀‖ = 1) {f : StrongDual ℝ X} (hf : ‖f‖ = 1) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀), 1 - 2 * η ≤ f x := by
  obtain ⟨x, hxK, hmax⟩ := exists_ekeland_max_of_isClosed
    (K := closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀)) isClosed_closure
    ⟨x₀, self_mem_closure_isometry_orbit x₀⟩ (g := fun z => f z) f.continuous
    ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      exact (le_abs_self _).trans ((abs_apply_le_norm_of_norm_eq_one hf z).trans
        ((norm_eq_of_mem_closure_isometry_orbit hz).trans hx₀).le)⟩ hη
  have hxn : ‖x‖ = 1 := (norm_eq_of_mem_closure_isometry_orbit hxK).trans hx₀
  have hS := fun S (hS : S ∈ skewHermitian X) =>
    abs_apply_le_of_ekeland (fun S hS z hz => exp_apply_mem_closure_isometry_orbit hS hz)
      hf hη.le hxn hxK hmax hS
  have h1 := one_le_abs_apply_add_of_skew h hxn hf hη.le hS
  rcases le_or_gt 0 (f x) with h0 | h0
  · refine ⟨x, hxK, ?_⟩
    rw [abs_of_nonneg h0] at h1
    linarith
  · refine ⟨-x, neg_mem_closure_isometry_orbit hxK, ?_⟩
    rw [abs_of_neg h0] at h1
    rw [map_neg]
    linarith

end Ekeland

/-- In a complete uniformly convex space with `n'(X) = 1`, the orbit of every unit vector
under the surjective linear isometries is dense in the unit sphere. -/
theorem mem_closure_isometry_orbit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [UniformConvexSpace X] (h : secondNumericalIndex X = 1) {x₀ y : X}
    (hx₀ : ‖x₀‖ = 1) (hy : ‖y‖ = 1) :
    y ∈ closure (Set.range fun g : X ≃ₗᵢ[ℝ] X => g x₀) := by
  obtain ⟨f, hf, hfy⟩ := exists_dual_eq_one y (by rw [hy]; exact one_ne_zero)
  rw [hy] at hfy
  rw [← closure_closure]
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨η, hη, hclose⟩ := exists_close_of_apply_near_one (E := X) hε
  obtain ⟨x, hxK, hfx⟩ :=
    exists_mem_closure_isometry_orbit_apply_ge h hx₀ hf (η := η / 4) (by positivity)
  have hxn : ‖x‖ = 1 := (norm_eq_of_mem_closure_isometry_orbit hxK).trans hx₀
  refine ⟨x, hxK, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact hclose f hf.le x y hxn.le hy.le (by linarith) (by rw [hfy]; linarith)

end UniformlyConvexSpacesSecondIndexOneHilbert

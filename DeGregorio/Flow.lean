module
public import DeGregorio.Fields
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Characteristics on a regular time interval

For a smooth flow on a compact time interval the derivative with respect
to the label solves the scalar stretching equation. Its explicit solution
establishes positivity before any division by the Jacobian. The same
integrating factor applies to the vorticity, including at a zero.
-/

@[expose] public section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio.Flow

theorem constant {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f 0 t) : f T = f 0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f)
    (f' := fun _ => 0) (a := 0) (b := T)
    (by rw [uIcc_of_le hT]; exact hd) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

theorem stretching {f q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hq : Continuous q)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f (q t * f t) t) :
    f T = f 0 * exp (∫ t in (0 : ℝ)..T, q t) := by
  let Q := fun t => ∫ s in (0 : ℝ)..t, q s
  have he := constant (f := fun t => f t * exp (-Q t)) hT (fun t ht => by
    have dQ : HasDerivAt Q (q t) t := intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable 0 t) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
    convert (hd t ht).fun_mul dQ.fun_neg.exp using 1
    ring)
  rw [show Q 0 = 0 by simp [Q], neg_zero, exp_zero, mul_one, exp_neg, ← div_eq_mul_inv] at he
  exact (div_eq_iff (exp_pos _).ne').mp he

theorem jacobian_deriv {X u : Field} (hX : Smooth X) (hu : Smooth u) (t α : ℝ)
    (h : ∀ β, dt X t β = u t (X t β)) :
    HasDerivAt (fun s => dx X s α) (dx u t (X t α) * dx X t α) t := by
  have he : dt (dx X) t α = dx u t (X t α) * dx X t α := by
    rw [hX.mixed, dx, show dt X t = u t ∘ X t from funext h]
    exact ((hu.space_deriv t (X t α)).comp α (hX.space_deriv t α)).deriv
  rw [← he]
  exact hX.space_smooth.time_deriv t α

theorem transport {T : ℝ} (hT : 0 ≤ T) {w u X : Field}
    (hw : Smooth w) (hu : Smooth u) (hX : Smooth X) (h₀ : ∀ α, X 0 α = α)
    (hv : ∀ t ∈ Icc 0 T, ∀ β, dt X t β = u t (X t β))
    (he : ∀ t ∈ Icc 0 T, ∀ x, material u w t x = dx u t x * w t x)
    (α : ℝ) :
    dx X T α = exp (∫ t in (0 : ℝ)..T, dx u t (X t α)) ∧
    0 < dx X T α ∧ w T (X T α) = w 0 α * dx X T α ∧
    (w 0 α = 0 → dx w T (X T α) = dx w 0 α) := by
  have hq : Continuous (fun t => dx u t (X t α)) :=
    (ContDiff.continuous hu.space_smooth).comp (continuous_id.prodMk (hX.time α).continuous)
  have hx (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt (fun s => X s α) (u t (X t α)) t := by
    rw [← hv t ht]
    exact hX.time_deriv t α
  have hJ := stretching (f := fun t => dx X t α) hT hq (fun t ht =>
    jacobian_deriv hX hu t α (hv t ht))
  have hj₀ : dx X 0 α = 1 := by
    rw [dx, show X 0 = fun x => x from funext h₀]
    exact (hasDerivAt_id' α).deriv
  rw [hj₀, one_mul] at hJ
  have hwt (t : ℝ) (ht : t ∈ Icc 0 T) : w t (X t α) = w 0 α * exp
      (∫ s in (0 : ℝ)..t, dx u s (X s α)) := by
    have h' := stretching (f := fun s => w s (X s α)) ht.1 hq (fun s hs => by
      have hs' := Icc_subset_Icc_right ht.2 hs
      have hwd := hw.particle (hx s hs')
      rw [he s hs'] at hwd
      exact hwd)
    rwa [h₀] at h'
  rw [hJ]
  refine ⟨rfl, exp_pos _, hwt T (right_mem_Icc.mpr hT), fun hz => ?_⟩
  have hs := constant (f := fun t => dx w t (X t α)) hT (fun t ht => by
    have hs' := hw.space_smooth.particle (hx t ht)
    rw [slope_at hw hu t (he t ht), hwt t ht, hz, zero_mul, zero_mul] at hs'
    exact hs')
  rwa [h₀] at hs

/-- The flow identity and the conservation of the signed slope at every
zero. The equations are required only on the time interval in question. -/
theorem characteristic {T : ℝ} (hT : 0 ≤ T) (w u X : ℝ → ℝ → ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hX : ContDiff ℝ ∞ (Function.uncurry X)) (h₀ : ∀ α, X 0 α = α)
    (hv : ∀ t ∈ Icc 0 T, ∀ β, deriv (fun s => X s β) t = u t (X t β))
    (he : ∀ t ∈ Icc 0 T, ∀ x,
      deriv (fun s => w s x) t + u t x * deriv (w t) x = deriv (u t) x * w t x)
    (α : ℝ) :
    deriv (X T) α = exp (∫ t in (0 : ℝ)..T, deriv (u t) (X t α)) ∧
    0 < deriv (X T) α ∧ w T (X T α) = w 0 α * deriv (X T) α ∧
    (w 0 α = 0 → deriv (w T) (X T α) = deriv (w 0) α) :=
  transport hT hw hu hX h₀ hv he α

end DeGregorio.Flow

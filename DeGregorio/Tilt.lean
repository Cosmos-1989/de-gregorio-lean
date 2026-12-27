module
public import DeGregorio.Interval
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Convexity of a corrected negative power of the Jacobian

For F = log J the loss of 0.93 in the second derivative still allows
a power p strictly less than one. Use p = 49/50. The tilt below is
centered at the left endpoint of the label interval.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flat

def Y (F : ℝ → ℝ) (x : ℝ) := exp (-49 / 50 * F x)
def tilted (F : ℝ → ℝ) (C a x : ℝ) := Y F x + C * (x - a) ^ 2
def tiltSlope (F : ℝ → ℝ) (C a x : ℝ) := Y F x * (-49 / 50 * deriv F x) + 2 * C * (x - a)

theorem Y_pos (F : ℝ → ℝ) (x : ℝ) : 0 < Y F x := exp_pos _

theorem Y_small {F : ℝ → ℝ} {x : ℝ} (h : 0 ≤ F x) : Y F x ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

theorem Y_deriv {F : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ F x) :
    HasDerivAt (Y F) (Y F x * (-49 / 50 * deriv F x)) x :=
  (h.hasDerivAt.const_mul (-49 / 50)).exp

theorem tilted_deriv {F : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ F x) (C a : ℝ) :
    HasDerivAt (tilted F C a) (tiltSlope F C a x) x := by
  have hd := ((((hasDerivAt_id' x).sub_const a).fun_pow 2).const_mul C)
  convert (Y_deriv h).fun_add hd using 1
  · rfl
  unfold tiltSlope
  ring

theorem slope_deriv {F : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ F x)
    (hd : DifferentiableAt ℝ (deriv F) x) (C a : ℝ) :
    HasDerivAt (tiltSlope F C a)
      (49 / 50 * Y F x * (49 / 50 * deriv F x ^ 2 - deriv (deriv F) x) + 2 * C) x := by
  have he := (Y_deriv h).fun_mul (hd.hasDerivAt.const_mul (-49 / 50))
  convert he.fun_add (((hasDerivAt_id' x).sub_const a).const_mul (2 * C)) using 1
  · rfl
  ring

theorem tilt_convex {a b C : ℝ} (F : ℝ → ℝ) (hc : 0 ≤ C)
    (h : ∀ x ∈ Icc a b, 0 ≤ F x)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hdd : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv F) x)
    (hbound : ∀ x ∈ Icc a b, deriv (deriv F) x ≤ C + 93 / 100 * deriv F x ^ 2) :
    ConvexOn ℝ (Icc a b) (tilted F C a) := by
  have h₁ x hx := tilted_deriv (hd x hx) C a
  have h₂ x hx := slope_deriv (hd x hx) (hdd x hx) C a
  have hmono : MonotoneOn (tiltSlope F C a) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (continuous_of_derivatives h₂)
      (fun x hx => (h₂ x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    have hm := interior_subset hx
    have hp := (Y_pos F x).le
    linarith only [hc, mul_le_mul_of_nonneg_left (hbound x hm) hp,
      mul_le_mul_of_nonneg_right (Y_small (h x hm)) hc, mul_nonneg hp (sq_nonneg (deriv F x))]
  refine MonotoneOn.convexOn_of_deriv (convex_Icc a b) (continuous_of_derivatives h₁)
    (fun x hx => (h₁ x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(h₁ x (interior_subset hx)).deriv, (h₁ y (interior_subset hy)).deriv]
  exact hmono (interior_subset hx) (interior_subset hy) hxy

theorem tilt_bounds {a b C : ℝ} (F : ℝ → ℝ) (hc : 0 ≤ C) (hl : b - a ≤ 1)
    {x : ℝ} (hx : x ∈ Icc a b) (h : 0 ≤ F x) :
    0 ≤ tilted F C a x ∧ tilted F C a x ≤ 1 + C := by
  have hsq : (x - a) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (by linarith [hx.2] : x - a ≤ 1) 2
  exact ⟨add_nonneg (Y_pos F x).le (mul_nonneg hc (sq_nonneg _)),
    add_le_add (Y_small h) (mul_le_of_le_one_right hc hsq)⟩

end DeGregorio.Flat

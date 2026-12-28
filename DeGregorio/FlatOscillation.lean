module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # A flat envelope for the oscillations in the introduction

Writing a = 1 - cos x and θ = cot (x/2) gives θ' = -1/a away from
the poles. The family P(1/a) exp(-1/a) sin(θ+c) closes under
differentiation up to smooth factors. At the poles the slope of the
whole product is bounded in absolute value by that of its envelope. -/

@[expose] public section
noncomputable section
open Real Polynomial Filter Topology
open scoped ContDiff
namespace DeGregorio.Oscillation

def gap (x : ℝ) := 1 - cos x

def phase (x : ℝ) := cot (x/2)

theorem gap_eq (x : ℝ) : gap x = 2 * sin (x/2)^2 := by
  unfold gap
  rw [← show 2 * (x/2) = x by ring,cos_two_mul',show 2*(x/2)/2 = x/2 by ring]
  nlinarith [sin_sq_add_cos_sq (x/2)]

theorem gap_deriv (x : ℝ) : HasDerivAt gap (sin x) x := by
  unfold gap
  simpa using (hasDerivAt_cos x).const_sub (1 : ℝ)

theorem phase_deriv {x : ℝ} (hx : gap x ≠ 0) :
    HasDerivAt phase (-(gap x)⁻¹) x := by
  rw [gap_eq] at hx ⊢
  have hs : sin (x/2) ≠ 0 := by
    intro h
    simp [h] at hx
  have hd := (hasDerivAt_id' x).div_const 2
  have ht := hd.cos.div hd.sin hs
  rw [show phase = ((fun y : ℝ => cos (y/2)) / (fun y => sin (y/2))) from
    funext fun y => cot_eq_cos_div_sin (y/2)]
  convert ht using 1
  field_simp
  nlinarith [sin_sq_add_cos_sq (x/2)]

def envelope (p : ℝ[X]) (x : ℝ) := p.eval (gap x)⁻¹ * expNegInvGlue (gap x)

def shift (p : ℝ[X]) := X ^ 2 * (p - derivative p)

theorem envelope_deriv (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (envelope p) (envelope (shift p) x * sin x) x :=
  (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (gap x)).comp x (gap_deriv x)

theorem bounded_factor {f g : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f 0 x)
    (hz : f x = 0) (hg : ∀ y, |g y| ≤ 1) : HasDerivAt (fun y => f y * g y) 0 x := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine squeeze_zero_norm (a := fun y => |slope f x y|) (fun y => ?_) ?_
  · rw [Real.norm_eq_abs,slope_def_field,slope_def_field,hz,zero_mul,sub_zero,sub_zero,
      abs_div,abs_div,abs_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (hg _)) (abs_nonneg _)
  · simpa using hf.abs

def wave (p : ℝ[X]) (c x : ℝ) := envelope p x * sin (phase x + c)

theorem wave_deriv (p : ℝ[X]) (c x : ℝ) :
    HasDerivAt (wave p c)
      (wave (shift p) c x * sin x - wave (X*p) (c+π/2) x) x := by
  by_cases hx : gap x = 0
  · have hz (q : ℝ[X]) : envelope q x = 0 := by simp [envelope,hx]
    have he : HasDerivAt (envelope p) 0 x := by
      simpa only [hz,zero_mul] using envelope_deriv p x
    simp only [wave,hz,zero_mul,sub_zero]
    exact bounded_factor he (hz p) (fun y => abs_sin_le_one _)
  · have h := (envelope_deriv p x).mul ((phase_deriv hx).add_const c).sin
    convert! h using 1
    simp only [wave,← add_assoc,sin_add_pi_div_two,envelope,eval_mul,eval_X]
    ring

theorem wave_smooth (p : ℝ[X]) (c : ℝ) : ContDiff ℝ ∞ (wave p c) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing p c with
  | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x =>
      (wave_deriv p c x).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr
      ⟨fun x => (wave_deriv p c x).differentiableAt,by simp,?_⟩
    rw [show deriv (wave p c) = fun x =>
      wave (shift p) c x * sin x - wave (X*p) (c+π/2) x from
        funext fun x => (wave_deriv p c x).deriv]
    exact ((ih (shift p) c).mul contDiff_sin).sub (ih (X*p) (c+π/2))

end DeGregorio.Oscillation

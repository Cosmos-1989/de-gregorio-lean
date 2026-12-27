module
public import DeGregorio.EnergyRate

/-! # An interpolation inequality modulo a divergence -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy

/-- The cubic absolute value has a signed square as derivative, up to a factor of three.
We differentiate the signed square itself, including at the origin. -/
theorem signed_square (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2*|x|) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · have d := (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x).neg
    rw [abs_of_neg h, show 2 * -x = 1 * -x + x * -1 by ring]
    apply d.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [abs_of_neg (show z < 0 from hz)]
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero, abs_zero, mul_zero, mul_zero]
    have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:={0}ᶜ))).abs
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (show z ≠ 0 from hz)]
  · have d := (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
    rw [abs_of_pos h, show 2*x = 1*x + x*1 by ring]
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    simp [abs_of_pos (show 0 < z from hz)]

def primitive (M : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * (f r * deriv f r ^ 5) + 250*M^3 *
    (deriv f r * (deriv (deriv f) r * |deriv (deriv f) r|))

def jet (M w x y z : ℝ) : ℝ :=
  2 * (x^6 + 5*w*x^4*y) + 250*M^3*(|y|^3 + 2*x*|y| *z)

def flux (M : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  jet M (f r) (deriv f r) (deriv (deriv f) r) (deriv (deriv (deriv f)) r)

theorem primitive_deriv (M : ℝ) {f : ℝ → ℝ} (hf : SmoothDatum f) (r : ℝ) :
    HasDerivAt (primitive M f) (flux M f r) r := by
  have d {g : ℝ → ℝ} (hg : SmoothDatum g) :=
    ((contDiff_infty_iff_deriv.mp hg.1).1 r).hasDerivAt
  have d₁ := d hf.derivative
  have d₂ := d hf.derivative.derivative
  have e := (((d hf).fun_mul (d₁.fun_pow 5)).const_mul 2).add
    ((d₁.fun_mul ((signed_square _).comp r d₂)).const_mul (250*M^3))
  convert e using 1 <;> try rfl
  unfold flux jet
  simp only [Function.comp_apply]
  rw [show |deriv (deriv f) r|^3 =
    deriv (deriv f) r^2*|deriv (deriv f) r| by rw [pow_succ, sq_abs]]
  norm_num
  ring

theorem mean_zero (M : ℝ) {f : ℝ → ℝ} (hf : SmoothDatum f) :
    Continuous (flux M f) ∧ (∫ r in (0:ℝ)..2*π, flux M f r) = 0 := by
  have c := hf.1.continuous
  have c₁ := hf.derivative.1.continuous
  have c₂ := hf.derivative.derivative.1.continuous
  have c₃ := hf.derivative.derivative.derivative.1.continuous
  have hc : Continuous (flux M f) := by unfold flux jet; fun_prop
  refine ⟨hc,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => primitive_deriv M hf r)
    (hc.intervalIntegrable _ _)]
  have p {g : ℝ → ℝ} (hg : SmoothDatum g) : g (2*π) = g 0 := by simpa using hg.2 0
  unfold primitive
  rw [p hf, p hf.derivative, p hf.derivative.derivative, sub_self]

end DeGregorio.Sobolev

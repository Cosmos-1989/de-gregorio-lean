module
public import DeGregorio.Energy
public import DeGregorio.TimeIntegral

/-!
# Stability estimate on a regular time slice

For the difference d of the two vorticities, add the derivative of u d²
to the energy density. The total derivative integrates to zero and
removes the top spatial derivative of d. The remaining terms cost at
most seven times the maximum bound on q, v, and vₓ times the energy.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
open scoped ContDiff
namespace DeGregorio.Energy

def rate (d c : ℝ → ℝ) := ∫ x in (0 : ℝ)..(2 * π), 2 * d x * c x

theorem mass_deriv {d : Field} (hd : Smooth d) (t : ℝ) :
    HasDerivAt (fun s => mass (d s)) (rate (d t) (dt d t)) t := by
  have hc : Continuous (Function.uncurry d) := ContDiff.continuous hd
  have hc' : Continuous (Function.uncurry (dt d)) := ContDiff.continuous hd.time_smooth
  apply differentiate_period (f := fun s x => d s x ^ 2) (g := fun s x => 2 * d s x * dt d s x)
  · exact hc.pow 2
  · exact (continuous_const.mul hc).mul hc'
  · intro s x
    simpa using (hd.time_deriv s x).fun_pow 2

private theorem exchange_bound {v M : ℝ} (d a : ℝ) (hv : |v| ≤ M) :
    |2 * d * a * v| ≤ M * (d ^ 2 + a ^ 2) := by
  have hs : 2 * |d| * |a| ≤ d ^ 2 + a ^ 2 := by
    nlinarith only [sq_nonneg (|d| - |a|), sq_abs d, sq_abs a]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm M]
  exact mul_le_mul hs hv (abs_nonneg _) (by positivity)

private theorem point_bound {q v r M : ℝ} (d a b : ℝ)
    (hq : |q| ≤ M) (hv : |v| ≤ M) (hr : |r| ≤ M) :
    |3 * q * d ^ 2 + 2 * d * b * v - 2 * d * a * r| ≤
      M * (5 * d ^ 2 + b ^ 2 + a ^ 2) := by
  have ht : |3 * q * d ^ 2| ≤ 3 * M * d ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg (sq_nonneg d)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  linarith only [ht, exchange_bound d b hv, exchange_bound d a hr]

private theorem flux {u d : ℝ → ℝ} (hu : SmoothDatum u) (hd : SmoothDatum d) :
    (∫ x in (0 : ℝ)..(2 * π), deriv (fun z => u z * d z ^ 2) x) = 0 := by
  have hf : ContDiff ℝ ∞ (fun x => u x * d x ^ 2) := hu.1.mul (hd.1.pow 2)
  have hf' := contDiff_infty_iff_deriv.mp hf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hf'.1 x).hasDerivAt)
      (hf'.2.continuous.intervalIntegrable _ _),
    show u (2 * π) = u 0 by simpa using hu.2 0, show d (2 * π) = d 0 by simpa using hd.2 0,
    sub_self]

theorem stability {u v a d c : ℝ → ℝ} {M : ℝ}
    (hu : SmoothDatum u) (ha : SmoothDatum a) (hd : SmoothDatum d)
    (hc : Continuous c) (hh : Hilbert d (deriv a))
    (hm : (∫ x in (0 : ℝ)..(2 * π), a x) = 0)
    (he : ∀ x, c x + u x * deriv d x =
      deriv u x * d x + deriv a x * v x - a x * deriv v x)
    (hq : ∀ x ∈ Icc 0 (2 * π), |deriv u x| ≤ M)
    (hv : ∀ x ∈ Icc 0 (2 * π), |v x| ≤ M)
    (hr : ∀ x ∈ Icc 0 (2 * π), |deriv v x| ≤ M) :
    |rate d c| ≤ 7 * M * mass d := by
  have hM := (abs_nonneg _).trans (hq 0 (left_mem_Icc.mpr two_pi_pos.le))
  have h₁ := hilbert hd.1.continuous ha.derivative.1.continuous hh
  have h₂ := poincare ha hm
  let G := fun z => u z * d z ^ 2
  have hG : ContDiff ℝ ∞ G := hu.1.mul (hd.1.pow 2)
  have ic : IntervalIntegrable (fun x => 2 * d x * c x) volume 0 (2 * π) :=
    ((continuous_const.mul hd.1.continuous).mul hc).intervalIntegrable _ _
  have ig : IntervalIntegrable (deriv G) volume 0 (2 * π) :=
    (contDiff_infty_iff_deriv.mp hG).2.continuous.intervalIntegrable _ _
  have power {f : ℝ → ℝ} (hf : SmoothDatum f) :
      IntervalIntegrable (fun x => f x ^ 2) volume 0 (2 * π) :=
    (hf.1.continuous.pow 2).intervalIntegrable _ _
  have id' := (power hd).const_mul 5
  have ib := power ha.derivative
  have ia := power ha
  have hpt (x : ℝ) (hx : x ∈ Icc 0 (2 * π)) :
      |2 * d x * c x + deriv G x| ≤ M * (5 * d x ^ 2 + deriv a x ^ 2 + a x ^ 2) := by
    have hg := (((contDiff_infty_iff_deriv.mp hu.1).1 x).hasDerivAt.fun_mul
      (((contDiff_infty_iff_deriv.mp hd.1).1 x).hasDerivAt.fun_pow 2)).deriv
    have heq : 2 * d x * c x + deriv G x =
        3 * deriv u x * d x ^ 2 + 2 * d x * deriv a x * v x - 2 * d x * a x * deriv v x := by
      unfold G
      rw [hg]
      norm_num
      linear_combination 2 * d x * he x
    rw [heq]
    exact point_bound _ _ _ (hq x hx) (hv x hx) (hr x hx)
  have hh' := intervalIntegral.integral_mono_on two_pi_pos.le (ic.add ig).abs
    (((id'.add ib).add ia).const_mul M) hpt
  have hmain := (intervalIntegral.abs_integral_le_integral_abs two_pi_pos.le).trans hh'
  rw [intervalIntegral.integral_add ic ig, show (∫ x in (0 : ℝ)..2 * π, deriv G x) = 0
    from flux hu hd, add_zero, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (id'.add ib) ia, intervalIntegral.integral_add id' ib,
    intervalIntegral.integral_const_mul] at hmain
  change |rate d c| ≤ M * (5 * mass d + mass (deriv a) + mass a) at hmain
  linarith only [hmain, mul_le_mul_of_nonneg_left h₁ hM, mul_le_mul_of_nonneg_left h₂ hM]

end DeGregorio.Energy

module
public import DeGregorio.RootArcs
public import DeGregorio.FisherGradient

/-!
# A Hardy estimate with the capped Fisher density

Past the radius |f'(0)|/B one has |f'(t)| ≤ 2Bt. Thus the
gradient term in Young's inequality can be paid by the cap
itself when the cap is active. This argument also applies when
there are other zeros inside the integration interval.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher
variable {f : ℝ → ℝ} {B t : ℝ}

theorem zero_flat_ae (hf : SmoothDatum f) : ∀ᵐ x, f x = 0 → deriv f x = 0 := by
  rw [ae_iff]
  apply Set.Countable.measure_zero
  refine (countable_setOfPred_isolated_right_within (s := {x | f x = 0})).mono ?_
  intro x hx
  obtain ⟨he,hd⟩ := not_imp.mp hx
  refine ⟨he,?_⟩
  rw [← empty_mem_iff_bot]
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (simple_isolated hf he hd).2] with y hy h
  exact False.elim (hy.2.ne (h hy.1).symm)

theorem capped_young (ht : 0 < t) (hs : |deriv f t| ≤ 2*B*t)
    (he : f t = 0 → deriv f t = 0) :
    2*|deriv f t| / t ≤ |f t| / t^2 + capped f B t := by
  rw [capped,← min_add_add_left]
  refine le_min ?_ ?_
  · by_cases hz : f t = 0
    · simp [hz,he hz,density]
    have hp := abs_pos.mpr hz
    rw [density]
    field_simp
    have hu := sq_nonneg (|f t| - t*|deriv f t|)
    rw [sub_sq,mul_pow,sq_abs (deriv f t)] at hu
    linarith only [hu]
  · refine le_add_of_nonneg_left (by positivity) |>.trans' ?_
    rw [div_le_iff₀ ht]
    linarith only [hs]

def V (f : ℝ → ℝ) (t : ℝ) := variation f 0 t
def q (f : ℝ → ℝ) (t : ℝ) := V f t / t
def rate (f : ℝ → ℝ) (t : ℝ) := |deriv f t| / t - V f t / t^2

theorem V_pos (f : ℝ → ℝ) (ht : 0 ≤ t) : 0 ≤ V f t := variation_nonneg f ht

theorem V_deriv (hf : SmoothDatum f) (t : ℝ) : HasDerivAt (V f) |deriv f t| t := by
  have hc := hf.derivative.1.continuous.abs
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem q_deriv (hf : SmoothDatum f) (ht : 0 < t) :
    HasDerivAt (q f) (rate f t) t := by
  refine ((V_deriv hf t).fun_div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
  unfold rate
  field_simp

theorem V_lower (hf : SmoothDatum f) (hz : f 0 = 0) (ht : 0 ≤ t) : |f t| ≤ V f t := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ => ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt)
    (hf.derivative.1.continuous.intervalIntegrable (μ := volume) 0 t)
  rw [hz,sub_zero] at he
  rw [← he]
  exact intervalIntegral.abs_integral_le_integral_abs ht

theorem slope_bound (hp : Flux.Profile f B) (ht : 0 ≤ t) :
    |deriv f t| ≤ |deriv f 0| + B*t := by
  have he := (abs_sub_abs_le_abs_sub _ _).trans (hp.lip t 0)
  rw [sub_zero,abs_of_nonneg ht] at he
  exact sub_le_iff_le_add'.mp he

theorem q_upper (hf : SmoothDatum f) (hp : Flux.Profile f B) (ht : 0 < t) :
    q f t ≤ |deriv f 0| + B*t := by
  rw [q,div_le_iff₀ ht,V,variation]
  have he := intervalIntegral.integral_mono_on ht.le
    (hf.derivative.1.continuous.abs.intervalIntegrable (μ := volume) 0 t)
    (intervalIntegrable_const (c := |deriv f 0| + B*t))
    (fun x hx => (slope_bound hp hx.1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.2 hp.pos.le)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] at he
  exact he

end DeGregorio.Hardy

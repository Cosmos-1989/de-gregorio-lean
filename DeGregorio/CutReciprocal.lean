module
public import DeGregorio.Bracket
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# An exact primitive at a positive Hilbert cutoff

Deleting the pole on a symmetric interval replaces the logarithm
by its constant value there. Keeping this identity at finite cutoff
will allow us to integrate in space before passing to a limit.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def pole (a t : ℝ) := if a < |t| then t⁻¹ else 0
def capped (a t : ℝ) := log (max a |t|)

theorem pole_meas (a : ℝ) : Measurable (pole a) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_id.abs.measurable)
    measurable_id.inv measurable_const

theorem pole_odd (a t : ℝ) : pole a (-t) = -pole a t := by simp [pole]; split <;> simp_all

theorem pole_bound {a : ℝ} (ha : 0 < a) (t : ℝ) : |pole a t| ≤ a⁻¹ := by
  unfold pole
  split
  · rename_i ht
    rw [abs_inv]
    exact inv_anti₀ ha ht.le
  rw [abs_zero]
  positivity

theorem pole_int {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    IntervalIntegrable (pole a) volume u v := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := a⁻¹) (s := uIoc u v)).integrable.mono'
    (pole_meas _).aestronglyMeasurable ?_
  exact Eventually.of_forall (pole_bound ha)

theorem pole_right {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, pole a t) = capped a b - log a := by
  have hs (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ a) : (∫ t in (0:ℝ)..d, pole a t) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a := 0) (b := d) (μ := volume))
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hd]
    intro t ht
    rw [pole,abs_of_nonneg ht.1,ite_eq_right (not_lt_of_ge (ht.2.trans hd'))]
  rw [capped,abs_of_nonneg hb]
  rcases le_total b a with h|h
  · rw [max_eq_left h,sub_self]
    exact hs _ hb h
  rw [max_eq_right h,
    ← intervalIntegral.integral_add_adjacent_intervals (pole_int ha 0 a) (pole_int ha a b),
    hs _ ha.le le_rfl,zero_add, ← log_div (ha.trans_le h).ne' ha.ne',
    ← integral_inv (by rw [uIcc_of_le h]; exact fun hc => ha.not_ge hc.1)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le h] at ht
  rw [pole,abs_of_pos (ha.trans ht.1),ite_eq_left ht.1]

theorem pole_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ t in (0:ℝ)..b, pole a t) = capped a b - log a := by
  rcases le_total 0 b with h|h
  · exact pole_right ha h
  have he := pole_right ha (neg_nonneg.mpr h)
  have hh := intervalIntegral.integral_comp_neg (a := 0) (b := b) (pole a)
  simp only [pole_odd,neg_zero,intervalIntegral.integral_neg,intervalIntegral.integral_symm
    (a := 0) (b := -b)] at hh
  simp only [capped,abs_neg] at he
  exact (neg_inj.mp hh).trans he

theorem pole_primitive {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    (∫ t in u..v, pole a t) = capped a v - capped a u := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (pole_int ha 0 u) (pole_int ha u v)
  rw [pole_zero ha,pole_zero ha] at he
  linarith only [he]

end DeGregorio.Line

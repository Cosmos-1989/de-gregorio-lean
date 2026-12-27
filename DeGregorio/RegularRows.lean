module
public import DeGregorio.PoleRemoval

/-!
# Absolute integrability after subtraction

A single integrable function of the displacement bounds all rows.
This gives an absolutely integrable product after multiplication by
the outer density and justifies the change in integration order.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Ray

theorem pole_moment : Integrable (fun h : ℝ => |h| * |primitive h|) := by
  refine (even_integral (H := fun h => |h| * |primitive h|)
    (fun h => by rw [abs_neg,primitive_odd,abs_neg]) ?_).1
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1/4:ℝ) < 0) 0).integrable.const_mul
    2).mono' ((measurable_id (α := ℝ)).norm.mul primitive_meas.norm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  have hp : 0 < h := hh
  have hs := sinh_pos_iff.mpr (show 0 < h/4 by positivity)
  have hc : 0 < 2*sinh (h/2) := mul_pos two_pos (sinh_pos_iff.mpr (half_pos hp))
  rw [norm_eq_abs, abs_mul,abs_abs,abs_abs,abs_of_pos hp,primitive,abs_of_pos (inv_pos.mpr hc),
    ← div_eq_mul_inv,div_le_iff₀ hc]
  change h ≤ 2 * exp (-1/4*h) * (2*sinh (h/2))
  rw [show -1/4*h = -(h/4) by ring,exp_neg,show h/2 = 2*(h/4) by ring,sinh_two_mul,cosh_eq]
  have hl := self_le_sinh_iff.mpr (show 0 ≤ h/4 by positivity)
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hl (exp_pos (h/4)).le,
    mul_pos hs (exp_pos (-(h/4)))]

def row (X H : ℝ → ℝ) (t h : ℝ) :=
  X (t+h) * H h + (X (t+h) - X t) * primitive h

def response (X H : ℝ → ℝ) (t : ℝ) := ∫ h, row X H t h

def UniformLip (X : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, ∀ t h : ℝ, |X (t+h) - X t| ≤ L * |h|

/-- A common integrable majorant suffices even when the density in log
coordinates has no global Lipschitz constant. -/
def RowControl (X : ℝ → ℝ) : Prop :=
  ∃ E : ℝ → ℝ, Integrable E ∧ ∀ t h : ℝ, |X (t+h) - X t| * |primitive h| ≤ E h

theorem UniformLip.rows {X : ℝ → ℝ} (hl : UniformLip X) : RowControl X := by
  obtain ⟨L,hL⟩ := hl
  exact ⟨_,pole_moment.const_mul L,fun t h =>
    (mul_le_mul_of_nonneg_right (hL t h) (abs_nonneg _)).trans_eq (mul_assoc _ _ _)⟩

theorem row_meas {X H : ℝ → ℝ} (hx : Measurable X) (hh : Measurable H) :
    Measurable (Function.uncurry (row X H)) := by
  have hm := hx.comp (measurable_fst.add measurable_snd)
  exact (hm.mul (hh.comp measurable_snd)).add
    ((hm.sub (hx.comp measurable_fst)).mul (primitive_meas.comp measurable_snd))

theorem response_meas {X H : ℝ → ℝ} (hx : Measurable X) (hh : Measurable H) :
    Measurable (response X H) :=
  (row_meas hx hh).stronglyMeasurable.integral_prod_right'.measurable

theorem uniform_bound {X H : ℝ → ℝ} (x : Decay X) (hl : RowControl X) (hi : Integrable H) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ t h, |row X H t h| ≤ B h := by
  obtain ⟨M,hM⟩ := x.bounded
  obtain ⟨E,hiE,hE⟩ := hl
  refine ⟨_,(hi.abs.const_mul M).add hiE,fun t h => ?_⟩
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,Pi.add_apply]
  exact add_le_add (mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
    (hE t h)

theorem row_int {X H : ℝ → ℝ} (x : Decay X) (hl : RowControl X) (hh : Measurable H)
    (hi : Integrable H) (t : ℝ) : Integrable (row X H t) := by
  obtain ⟨B,hb,he⟩ := uniform_bound x hl hi
  have hm : Measurable (row X H t) :=
    (row_meas x.cont.measurable hh).comp (measurable_const.prodMk measurable_id)
  exact hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun h => he t h)

theorem rows_int {X H : ℝ → ℝ} (x : Decay X) (hl : RowControl X) (hh : Measurable H)
    (hi : Integrable H) :
    Integrable (Function.uncurry fun t h => X t * row X H t h) plane := by
  obtain ⟨B,hb,he⟩ := uniform_bound x hl hi
  have hm := (x.cont.measurable.comp measurable_fst).mul (row_meas x.cont.measurable hh)
  refine (x.integrable.abs.mul_prod hb).mono' hm.aestronglyMeasurable ?_
  filter_upwards with z
  change ‖X z.1 * row X H z.1 z.2‖ ≤ |X z.1| * B z.2
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (he _ _) (abs_nonneg _)

end DeGregorio.Ray

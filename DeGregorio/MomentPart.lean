module
public import DeGregorio.FisherTaylor
public import DeGregorio.BandErrors
public import DeGregorio.TimeIntegral

/-!
# A finite part on one ray

Subtract the constant globally and the linear term up to radius one.
The constant subtraction cancels between the two orientations. It
makes the functional well defined even away from a material zero.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment

def cutoff (r : ℝ) := if r ≤ 1 then r else 0

def residual (f : ℝ → ℝ) (r : ℝ) :=
  (f r - deriv f 0 * cutoff r - f 0) / r^2

def finite (f : ℝ → ℝ) := ∫ r in Ioi (0:ℝ), residual f r

def majorant (B M r : ℝ) := if r ≤ 1 then B else 2*M/r^2

theorem inverse_square {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => (r^2)⁻¹) (Ioi a) := by
  have ht := integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) ha
  refine ht.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change x ^ (-(2 : ℝ)) = _
  rw [rpow_neg (ha.trans (mem_Ioi.mp hx)).le, Real.rpow_ofNat]

theorem majorant_int (B M : ℝ) : IntegrableOn (majorant B M) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · refine (integrableOn_const (C := B) (s := Ioc (0:ℝ) 1)).congr_fun
      (fun x hx => ?_) measurableSet_Ioc
    rw [majorant,ite_eq_left hx.2]
  have hi : IntegrableOn (fun x : ℝ => 2*M*(x^2)⁻¹) (Ioi 1) :=
    (inverse_square zero_lt_one).integrable.const_mul (2*M)
  refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
  rw [majorant,ite_eq_right (not_le.mpr (mem_Ioi.mp hx)),div_eq_mul_inv]

theorem residual_meas {f : ℝ → ℝ} (hf : Continuous f) : Measurable (residual f) := by
  have hm : Measurable cutoff :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id measurable_const
  exact ((hf.measurable.sub (measurable_const.mul hm)).sub measurable_const).div
    (measurable_id.pow_const 2)

theorem residual_le {f : ℝ → ℝ} {B M r : ℝ} (h : Flux.Profile f B)
    (hm : ∀ x, |f x| ≤ M) (hr : 0 < r) :
    ‖residual f r‖ ≤ majorant B M r := by
  rw [norm_eq_abs,residual,abs_div,abs_of_pos (pow_pos hr _),cutoff,majorant]
  split
  · rw [div_le_iff₀ (pow_pos hr _)]
    simpa only [sub_zero,sq_abs] using h.taylor 0 r
  rw [mul_zero,sub_zero,two_mul]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hm _) (hm _)))
    (sq_nonneg _)

theorem residual_int {f : ℝ → ℝ} (hf : SmoothDatum f) : IntegrableOn (residual f) (Ioi 0) := by
  obtain ⟨B,h⟩ := Flux.profile_of_smooth hf
  refine (majorant_int B (supNorm f)).integrable.mono'
    (residual_meas hf.1.continuous).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact residual_le h (supNorm_bound hf.1.continuous hf.2) hr

end DeGregorio.Moment

module
public import DeGregorio.FisherDescent

/-!
# Subtracting both endpoint poles on the whole arc

The error is at most four times the Lipschitz constant of the
derivative. This estimate does not deteriorate on short arcs or
when a slope vanishes.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.SignArc
open Fisher
variable {f : ℝ → ℝ} {B l r x : ℝ} (a : SignArc f l r)
include a

theorem remainder_bound (h : Flux.Profile f B) (hx : x ∈ Ioo l r) :
    |remainder f l r x| ≤ 4*B := by
  have hl := sub_pos.mpr hx.1
  have hr := sub_pos.mpr hx.2
  have hp := abs_pos.mpr (a.interior x hx)
  have hb := h.pos
  obtain ⟨al,bl⟩ := h.at_endpoint a.left x
  obtain ⟨ar,br⟩ := h.at_endpoint a.right x
  rw [abs_of_pos hl] at al bl
  rw [abs_of_neg (sub_neg.mpr hx.2),neg_sub] at ar br
  have h₁ : 0 ≤ |deriv f l|/(x-l) := by positivity
  have h₂ : 0 ≤ |deriv f r|/(r-x) := by positivity
  rw [remainder,abs_le]
  constructor
  · have hi := pole_lower hp hl al bl
    have hj := pole_lower hp hr ar br
    rw [sq_abs] at hi hj
    have hg := h.gap a.left a.right a.length
    unfold density
    rcases le_total (x-l) (r-x) with he|he
    · have hs : |deriv f r|/(r-x) ≤ 2*B :=
        (div_le_iff₀ hr).mpr (hg.1.trans (by linarith [mul_le_mul_of_nonneg_left he hb.le]))
      linarith only [hs,hi]
    have hs : |deriv f l|/(x-l) ≤ 2*B :=
      (div_le_iff₀ hl).mpr (hg.2.trans (by linarith [mul_le_mul_of_nonneg_left he hb.le]))
    linarith only [hs,hj]
  rcases le_or_gt (density f x) (4*B) with he|he
  · linarith only [he,h₁,h₂]
  rcases a.close_endpoint h hx he with hc|hc
  · have hi := pole_upper hp hl hb al bl hc
    rw [sq_abs] at hi
    unfold density
    linarith only [hi,h₂,hb]
  have hj := pole_upper hp hr hb ar br hc
  rw [sq_abs] at hj
  unfold density
  linarith only [hj,h₁,hb]

theorem remainder_int (h : Flux.Profile f B) :
    IntervalIntegrable (remainder f l r) volume l r := by
  have hm : Measurable (remainder f l r) :=
    (((measurable_deriv f).pow_const 2).div h.diff.continuous.measurable.norm |>.sub
      (measurable_const.div (measurable_id.sub measurable_const))).sub
        (measurable_const.div (measurable_const.sub measurable_id))
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le a.length.le,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (C := 4*B) (s := Ioo l r)).integrable.mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact a.remainder_bound h ht

theorem remainder_integral (h : Flux.Profile f B) :
    |∫ x in l..r, remainder f l r x| ≤ 4*B*(r-l) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le a.length.le).mp
    (a.remainder_int h)
  rw [intervalIntegral.integral_of_le a.length.le,← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have he : ∀ᵐ x ∂volume.restrict (Ioc l r), ‖remainder f l r x‖ ≤ 4*B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne r)] with x hx hn
    exact a.remainder_bound h ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩
  refine (integral_mono_ae hi.integrable.norm (integrable_const _) he).trans_eq ?_
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr a.length.le),smul_eq_mul,
    mul_comm]

end DeGregorio.SignArc

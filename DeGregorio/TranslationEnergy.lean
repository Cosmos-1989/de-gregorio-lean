module
public import DeGregorio.MeanSquare

/-!
# Translation estimates for the energy
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Ray

def shiftEnergy (F : ℝ → ℝ) (h : ℝ) := ∫ t, (F t - F (t+h))^2

theorem shift_nonneg (F : ℝ → ℝ) (h : ℝ) : 0 ≤ shiftEnergy F h :=
  integral_nonneg (fun _ => sq_nonneg _)

theorem shift_meas {F : ℝ → ℝ} (hf : Measurable F) : StronglyMeasurable (shiftEnergy F) := by
  have hm : Measurable (fun z : ℝ × ℝ => (F z.1 - F (z.1+z.2))^2) :=
    ((hf.comp measurable_fst).sub (hf.comp (measurable_fst.add measurable_snd))).pow_const 2
  exact hm.stronglyMeasurable.integral_prod_left'

theorem shift_even (F : ℝ → ℝ) (h : ℝ) : shiftEnergy F (-h) = shiftEnergy F h := by
  unfold shiftEnergy
  rw [← integral_add_right_eq_self (fun t => (F t - F (t + -h))^2) h]
  simp only [add_neg_cancel_right, sub_sq_comm (F (_+h))]

theorem shift_l2 {F : ℝ → ℝ} (hf : Measurable F) (hi : Integrable (fun x => F x^2)) (h : ℝ) :
    Integrable (fun t => (F t - F (t+h))^2) ∧ shiftEnergy F h ≤ 4 * ∫ t, F t^2 := by
  have hm : Measurable (fun t => (F t - F (t+h))^2) :=
    (hf.sub (hf.comp (measurable_id.add measurable_const))).pow_const 2
  have hj := hi.comp_add_right h
  have hb : Integrable (fun x => 2 * (F x ^ 2 + F (x+h)^2)) := (hi.add hj).const_mul 2
  have he (t : ℝ) : (F t - F (t+h))^2 ≤ 2 * (F t ^ 2 + F (t+h)^2) := by
    nlinarith only [sq_nonneg (F t + F (t+h))]
  have hd := hb.mono' hm.aestronglyMeasurable
    (Eventually.of_forall (fun t => by rw [norm_eq_abs,abs_sq]; exact he t))
  refine ⟨hd,(integral_mono hd hb he).trans_eq ?_⟩
  rw [integral_const_mul, integral_add hi hj, integral_add_right_eq_self (fun t => F t^2)]
  ring

theorem shift_h1_pos {F G : ℝ → ℝ} (hf : Measurable F) (hi : Integrable (fun x => F x^2))
    (hg : Continuous G) (hj : Integrable (fun x => G x^2))
    (hd : ∀ x, HasDerivAt F (G x) x) {h : ℝ} (hh : 0 < h) :
    shiftEnergy F h ≤ h^2 * ∫ t, G t^2 := by
  obtain ⟨hI,hE⟩ := window_integral (g := fun x => G x^2) (hg.pow 2) hj hh
  refine (integral_mono (shift_l2 hf hi h).1 (hI.const_mul h)
    (fun t => translated_square hg hd t hh)).trans_eq ?_
  rw [integral_const_mul, hE]
  ring

theorem shift_h1 {F G : ℝ → ℝ} (hi : Integrable (fun x => F x^2))
    (hg : Continuous G) (hj : Integrable (fun x => G x^2))
    (hd : ∀ x, HasDerivAt F (G x) x) (h : ℝ) :
    shiftEnergy F h ≤ h^2 * ∫ t, G t^2 := by
  have hf := (continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)).measurable
  rcases lt_trichotomy h 0 with hh|hh|hh
  · simpa only [shift_even,neg_sq] using shift_h1_pos hf hi hg hj hd (neg_pos.mpr hh)
  · simp [hh,shiftEnergy]
  exact shift_h1_pos hf hi hg hj hd hh

theorem k_order {h : ℝ} (hh : |h| ≤ 1) : h^2 * k h ≤ cosh 1 := by
  by_cases hz : h = 0
  · simpa [hz] using (cosh_pos 1).le
  have hs : 0 < 4 * sinh (h/2)^2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (sinh_ne_zero.mpr (div_ne_zero hz (by norm_num))))
  have hm : |h/2| ≤ |sinh (h/2)| := by rw [abs_sinh]; exact self_le_sinh_iff.mpr (abs_nonneg _)
  have hc : cosh (h/2) ≤ cosh 1 :=
    cosh_le_cosh.mpr (by rw [abs_div,abs_one,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  rw [k,← mul_div_assoc,div_le_iff₀ hs,mul_comm (cosh 1)]
  exact mul_le_mul (by nlinarith only [sq_le_sq.mpr hm]) hc (cosh_pos _).le hs.le

end DeGregorio.Ray

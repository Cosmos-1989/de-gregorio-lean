module
public import DeGregorio.RawKernel

/-!
# Exponential substitution at a positive cutoff

The change of variables is carried out on each row separately.
It preserves integrability as well as the value of the integral.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def puncture (r a : ℝ) := Ioi 0 ∩ {s : ℝ | a < |s-r|}

theorem exp_row {t : ℝ} {f g : ℝ → ℝ} (hg : Integrable g)
    (he : ∀ h : ℝ, exp (t+h) * f (exp (t+h)) = g h) :
    IntegrableOn f (Ioi 0) ∧ (∫ s in Ioi (0:ℝ), f s) = ∫ h, g h := by
  have he' : (fun v => exp v • f (exp v)) = fun v => g (v + -t) := by
    funext v
    rw [← he,add_left_comm t,add_neg_cancel,add_zero,smul_eq_mul]
  rw [← integrable_comp_exp, ← integral_comp_exp, he',integral_add_right_eq_self]
  exact ⟨hg.comp_add_right _,rfl⟩

theorem exp_cut {t a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hg : IntegrableOn g (kept (a/exp t)))
    (he : ∀ h : ℝ, h ≠ 0 → exp (t+h) * f (exp (t+h)) = g h) :
    IntegrableOn f (puncture (exp t) a) ∧
    (∫ s in puncture (exp t) a, f s) = ∫ h in kept (a/exp t), g h := by
  let S := {s : ℝ | a < |s-exp t|}
  have hs : MeasurableSet S :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
  have hu := kept_meas (a/exp t)
  have hc (h : ℝ) : exp (t+h) ∈ S ↔ h ∈ kept (a/exp t) := by
    change a < |exp (t+h)-exp t| ↔ a/exp t < |exp h-1|
    rw [div_lt_iff₀ (exp_pos _),exp_add]
    rw [show exp t * exp h - exp t = (exp h-1)*exp t by ring,abs_mul,abs_of_pos (exp_pos t)]
  have eq (h : ℝ) : exp (t+h) * S.indicator f (exp (t+h)) =
      (kept (a/exp t)).indicator g h := by
    by_cases hh : h ∈ kept (a/exp t)
    · have hn : h ≠ 0 := by
        rintro rfl
        have h₀ : a < |exp (t+0)-exp t| := (hc _).mpr hh
        simp only [add_zero,sub_self,abs_zero] at h₀
        exact ha.not_gt h₀
      rw [indicator_of_mem ((hc _).mpr hh),indicator_of_mem hh,he _ hn]
    rw [indicator_of_notMem (mt (hc _).mp hh),indicator_of_notMem hh,mul_zero]
  have hv := exp_row ((integrable_indicator_iff hu).mpr hg) eq
  rw [integrableOn_indicator_iff hs.nullMeasurableSet,inter_comm S,setIntegral_indicator hs,
    integral_indicator hu] at hv
  exact hv

theorem relative_width (r : ℝ) (hr : 0 < r) :
    Tendsto (fun a : ℝ => a/r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [zero_div,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := 0) (s := Ioi (0:ℝ)))).div_const r
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact div_pos ha hr

end DeGregorio.Ray

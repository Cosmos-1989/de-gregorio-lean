module
public import DeGregorio.RayEnergy

/-!
# The two diagonal terms from polarization

The integrability of the diagonal term on the plane follows from the
exact row calculation. In particular the divergent term is integrated
before it is subtracted.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

def diag (F : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) := F z.1 ^ 2 * cut a z
def weighted (F : ℝ → ℝ) (t : ℝ) := exp t * F t ^ 2

theorem cut_row (t : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => cut a (t,v)) ∧
    (∫ v, cut a (t,v)) = 2 * exp t/a + remainder (exp t) a := by
  have hs : MeasurableSet {v : ℝ | a < |exp t - exp v|} :=
    measurableSet_lt measurable_const (show Continuous (fun v : ℝ => |exp t - exp v|)
      by fun_prop).measurable
  have he : (fun v => cut a (t,v)) =
      {v : ℝ | a < |exp t - exp v|}.indicator (fun v => k (t-v)) := by
    funext v
    simp only [cut, indicator, mem_ofPred_eq]
  have h := cutoff_integral (exp_pos t) ha
  rw [log_exp] at h
  rw [he,integrable_indicator_iff hs, integral_indicator hs,h.2]
  exact ⟨h.1,by unfold remainder; ring⟩

theorem diag_row (F : ℝ → ℝ) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ v, diag F a (t,v)) = 2/a * weighted F t + remainder (exp t) a * F t^2 := by
  simp only [diag, integral_const_mul,(cut_row t ha).2,weighted]
  ring

theorem rem_integrable {F : ℝ → ℝ} (hi : Integrable (fun t => F t^2))
    {a : ℝ} (ha : 0 < a) : Integrable (fun t => remainder (exp t) a * F t^2) := by
  have hc : Continuous (fun t => remainder (exp t) a) := by unfold remainder; fun_prop
  refine hi.bdd_mul (c := 2) hc.aestronglyMeasurable (Eventually.of_forall (fun t => ?_))
  rw [norm_eq_abs]
  exact (remainder_le (exp_pos t) ha).trans (mul_le_of_le_one_right
    (by norm_num) (min_le_left _ _))

theorem diag_integrable {F : ℝ → ℝ} (hf : Measurable F)
    (hi : Integrable (fun t => F t^2)) (hw : Integrable (weighted F))
    {a : ℝ} (ha : 0 < a) : Integrable (diag F a) plane := by
  have hm : Measurable (diag F a) :=
    ((hf.comp measurable_fst).pow_const 2).mul (cut_meas a)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun t => (cut_row t ha).1.const_mul (F t^2), ?_⟩
  have hn (t v : ℝ) : ‖diag F a (t,v)‖ = diag F a (t,v) := by
    rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ diag F a (t,v) from
      mul_nonneg (sq_nonneg _) (cut_nonneg _ _))]
  simp_rw [hn,diag_row F _ ha]
  exact (hw.const_mul (2/a)).add (rem_integrable hi ha)

theorem diag_eq {F : ℝ → ℝ} (hf : Measurable F)
    (hi : Integrable (fun t => F t^2)) (hw : Integrable (weighted F))
    {a : ℝ} (ha : 0 < a) :
    (∫ z, diag F a z ∂plane) =
      2/a * (∫ t, weighted F t) + ∫ t, remainder (exp t) a * F t^2 := by
  rw [integral_prod _ (diag_integrable hf hi hw ha)]
  simp_rw [diag_row F _ ha]
  rw [integral_add (hw.const_mul _) (rem_integrable hi ha), integral_const_mul]

end DeGregorio.Ray

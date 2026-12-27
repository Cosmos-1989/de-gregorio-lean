module
public import DeGregorio.RowRemainder

/-!
# The energy integral on the logarithmic plane

A physical diagonal deletion is symmetric under exchange of the two
logarithmic variables. Restore the diagonal by dominated convergence
only for the square of the difference.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

abbrev plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
def energyDensity (F : ℝ → ℝ) (z : ℝ × ℝ) := (F z.1 - F z.2)^2 * k (z.1-z.2)
def cut (a : ℝ) (z : ℝ × ℝ) :=
  if a < |exp z.1 - exp z.2| then k (z.1-z.2) else 0
def differences (F : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) := (F z.1 - F z.2)^2 * cut a z

theorem k_measurable : Measurable k := by
  exact ((continuous_cosh.comp (continuous_id.div_const (2:ℝ))).measurable).div
    (measurable_const.mul (((continuous_sinh.comp
      (continuous_id.div_const (2:ℝ))).measurable).pow_const 2))

theorem energy_nonneg (F : ℝ → ℝ) (z : ℝ × ℝ) : 0 ≤ energyDensity F z :=
  mul_nonneg (sq_nonneg _) (k_nonneg _)

theorem energy_measurable {F : ℝ → ℝ} (hf : Measurable F) : Measurable (energyDensity F) :=
  (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2).mul
    (k_measurable.comp (measurable_fst.sub measurable_snd))

theorem D_eq {F : ℝ → ℝ} (hf : Measurable F) :
    D F = ∫⁻ z, ENNReal.ofReal (energyDensity F z) ∂plane :=
  (lintegral_prod _ (energy_measurable hf).ennreal_ofReal.aemeasurable).symm

theorem finite_iff {F : ℝ → ℝ} (hf : Measurable F) :
    D F ≠ ⊤ ↔ Integrable (energyDensity F) plane := by
  rw [D_eq hf]
  exact lintegral_ofReal_ne_top_iff_integrable (energy_measurable hf).aestronglyMeasurable
    (Eventually.of_forall (energy_nonneg F))

theorem D_value {F : ℝ → ℝ} (hf : Measurable F) :
    (∫ z, energyDensity F z ∂plane) = (D F).toReal := by
  rw [D_eq hf]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (energy_nonneg F))
    (energy_measurable hf).aestronglyMeasurable

theorem cut_nonneg (a : ℝ) (z : ℝ × ℝ) : 0 ≤ cut a z := by
  unfold cut
  split
  · exact k_nonneg _
  exact le_rfl

theorem cut_swap (a : ℝ) (z : ℝ × ℝ) : cut a z.swap = cut a z := by
  simp only [cut, Prod.fst_swap, Prod.snd_swap, abs_sub_comm (exp z.2) (exp z.1),
    ← neg_sub z.1 z.2, kernel_even]

theorem cut_meas (a : ℝ) : Measurable (cut a) := by
  exact Measurable.ite (measurableSet_lt measurable_const
    (show Continuous (fun z : ℝ × ℝ => |exp z.1 - exp z.2|) by fun_prop).measurable)
    (k_measurable.comp (measurable_fst.sub measurable_snd)) measurable_const

theorem diff_meas {F : ℝ → ℝ} (hf : Measurable F) (a : ℝ) :
    Measurable (differences F a) :=
  (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const 2).mul (cut_meas a)

theorem diff_le (F : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) :
    ‖differences F a z‖ ≤ energyDensity F z := by
  rw [norm_eq_abs, differences, abs_of_nonneg (mul_nonneg (sq_nonneg _) (cut_nonneg _ _))]
  unfold cut
  split
  · exact le_rfl
  rw [mul_zero]
  exact energy_nonneg _ _

theorem diff_integrable {F : ℝ → ℝ} (hf : Measurable F) (hd : D F ≠ ⊤) (a : ℝ) :
    Integrable (differences F a) plane :=
  ((finite_iff hf).mp hd).mono' (diff_meas hf a).aestronglyMeasurable
    (Eventually.of_forall (diff_le F a))

theorem diff_limit {F : ℝ → ℝ} (hf : Measurable F) (hd : D F ≠ ⊤) :
    Tendsto (fun a => ∫ z, differences F a z ∂plane) (𝓝[>] 0) (𝓝 (D F).toReal) := by
  rw [← D_value hf]
  refine tendsto_integral_filter_of_dominated_convergence (energyDensity F)
    (Eventually.of_forall fun a => (diff_meas hf a).aestronglyMeasurable)
    (Eventually.of_forall fun a => Eventually.of_forall (diff_le F a)) ((finite_iff hf).mp hd)
    (Eventually.of_forall fun z => ?_)
  apply tendsto_const_nhds.congr'
  by_cases hz : z.1 = z.2
  · exact Eventually.of_forall (fun a => by simp [energyDensity,differences,hz])
  have hh := abs_pos.mpr (sub_ne_zero.mpr (exp_injective.ne hz))
  filter_upwards [Ioo_mem_nhdsGT hh] with a ha
  simp only [differences,energyDensity,cut,ha.2,ite_true]

end DeGregorio.Ray

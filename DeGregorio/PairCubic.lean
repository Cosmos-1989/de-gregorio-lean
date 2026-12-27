module
public import DeGregorio.OddCorrelation
public import DeGregorio.Interior

/-!
# Absolute convergence of the two orders separately

The incoming and outgoing parts are each integrable with the
inverse-cube weight before taking any signed difference.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Fisher

def weightedPair (f : ℝ → ℝ) (x r : ℝ) := Flux.pair f r x / r^3

def signedPair (f : ℝ → ℝ) (x r : ℝ) :=
  (Flux.pair (-f) r x - Flux.pair f r x)/r^3

def interaction (f : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), signedPair f x r

theorem neg_data {f : ℝ → ℝ} (hf : SmoothDatum f) : SmoothDatum (-f) :=
  ⟨hf.1.neg,fun x => congrArg Neg.neg (hf.2 x)⟩

theorem inverse_cube_tail {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => (r^3)⁻¹) (Ioi a) := by
  have ht := integrableOn_Ioi_rpow_of_lt (a := -(3 : ℝ)) (by norm_num) ha
  refine ht.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change x ^ (-(3 : ℝ)) = _
  rw [rpow_neg (ha.trans (mem_Ioi.mp hx)).le, Real.rpow_ofNat]

variable {f : ℝ → ℝ}

theorem third_marginal (hf : SmoothDatum f) :
    IntegrableOn (fun r => Flux.mass f r / r^3) (Ioi (0:ℝ)) := by
  obtain ⟨B,h⟩ := Flux.profile_of_smooth hf
  have hc := Flux.mass_cont hf.1.continuous
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · have hm := hc.measurable.div (measurable_id.pow_const 3)
    refine (integrableOn_const (C := Flux.massCost B) (s := Ioc (0:ℝ) 1)).integrable.mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_eq_abs,abs_div,abs_of_nonneg (Flux.mass_nonneg f r),abs_of_pos (pow_pos hr.1 _),
      div_le_iff₀ (pow_pos hr.1 _)]
    exact h.small_mass hr
  simp only [div_eq_mul_inv]
  exact (inverse_cube_tail zero_lt_one).integrable.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun r => by
      rw [norm_eq_abs]
      exact Flux.mass_bound (supNorm_bound hf.1.continuous hf.2) r))

theorem pair_absolute (hf : SmoothDatum f) :
    Integrable (Function.uncurry (weightedPair f))
      (Flux.periodMeasure.prod (volume.restrict (Ioi 0))) := by
  have hc := hf.1.continuous
  have hm : Measurable (Function.uncurry (weightedPair f)) := by
    have hv : Continuous (fun p : ℝ × ℝ => Flux.pair f p.2 p.1) := by
      unfold Flux.pair; fun_prop
    exact hv.measurable.div (measurable_snd.pow_const 3)
  refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall (fun r =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
        (((Flux.pair_cont hc r).div_const (r^3)).intervalIntegrable _ _))
  refine (third_marginal hf).integrable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hp : 0 < r := hr
  simp only [Function.uncurry_apply_pair,weightedPair,Flux.periodMeasure,
    norm_eq_abs,abs_div,abs_of_nonneg (Flux.pair_nonneg f r _),abs_of_pos (pow_pos hp _),
    Flux.mass,intervalIntegral.integral_of_le two_pi_pos.le,integral_div]

theorem signed_absolute (hf : SmoothDatum f) :
    Integrable (Function.uncurry (signedPair f))
      (Flux.periodMeasure.prod (volume.restrict (Ioi 0))) := by
  have he := (pair_absolute (neg_data hf)).sub (pair_absolute hf)
  apply he.congr
  exact Eventually.of_forall fun p => by
    simp only [Function.uncurry,Pi.sub_apply,signedPair,weightedPair,sub_div]

theorem imbalance_int (hf : SmoothDatum f) :
    IntegrableOn (fun r => imbalance f r / r^3) (Ioi (0:ℝ)) := by
  simp only [imbalance,sub_div]
  exact (third_marginal (neg_data hf)).sub (third_marginal hf)

theorem interaction_eq (hf : SmoothDatum f) :
    interaction f = ∫ r in Ioi (0:ℝ), imbalance f r / r^3 := by
  rw [interaction,intervalIntegral.integral_of_le two_pi_pos.le,
    integral_integral_swap (signed_absolute hf)]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hc := hf.1.continuous
  dsimp only
  rw [imbalance,Flux.mass,Flux.mass,← intervalIntegral.integral_sub
    ((Flux.pair_cont hc.neg r).intervalIntegrable _ _) ((Flux.pair_cont hc r).intervalIntegrable _ _),
    intervalIntegral.integral_of_le two_pi_pos.le,← integral_div]
  rfl

end DeGregorio.Fisher

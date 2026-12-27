module
public import DeGregorio.BoundedRays
public import DeGregorio.IteratedPV
public import DeGregorio.Interior

/-!
# Uniform subtraction for the noncompact signed ray

Rapid oscillations at infinity cost a square root of the displacement.
This still makes the pole absolutely integrable after subtraction.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

theorem pole_half : Integrable (fun h : ℝ => √|h| * |primitive h|) := by
  refine (even_integral (H := fun h => √|h| * |primitive h|)
    (fun h => by rw [abs_neg,primitive_odd,abs_neg]) ?_).1
  have hm : Measurable (fun h => √|h| * |primitive h|) :=
    measurable_id.norm.sqrt.mul primitive_meas.norm
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · refine (Flux.root_integrable zero_le_one).integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    have hp := hh.1
    rw [norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ √|h| * |primitive h|),
      abs_of_pos hp,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
    refine (mul_le_mul_of_nonneg_left (primitive_bound hp) (sqrt_nonneg _)).trans_eq ?_
    have hs := sq_sqrt hp.le
    field_simp
    exact hs
  refine pole_moment.integrableOn.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  have hp : 1 < h := hh
  rw [norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ √|h| * |primitive h|),
    abs_of_pos (zero_lt_one.trans hp)]
  exact mul_le_mul_of_nonneg_right ((sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩) : √h ≤ h) (abs_nonneg _)

theorem bounded_rows {n : ℝ → ℝ} {P : ℝ} (h : Flux.Test n P) (hz : n 0 = 0) :
    RowControl (transformed (3/2) n) := by
  refine ⟨_,(pole_half.const_mul (2*P)).add (pole_moment.const_mul P),fun t s => ?_⟩
  refine (mul_le_mul_of_nonneg_right (transform_change h hz t s) (abs_nonneg _)).trans_eq ?_
  simp only [Pi.add_apply,add_mul,mul_assoc]

theorem bounded_pv {n : ℝ → ℝ} {P : ℝ} (h : Flux.Test n P) (hz : n 0 = 0) :
    D (profile (3/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r → IsPV (fun s => n s * rawOne r s) r (g r)) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -(D (profile (3/2) n)).toReal := by
  have a := bounded_admissible h hz
  have hu := bounded_rows h hz
  have he : index 1 = 3/2 := by norm_num [index]
  rw [← he] at a hu ⊢
  refine ⟨a.finite,_,first_correction.principal_cont a hu,
    fun _ hr => first_correction.inner a hu one_matches hr,?_⟩
  simpa only [Nat.cast_one,neg_one_mul] using! first_correction.outer a hu

end DeGregorio.Ray

module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Removing a logarithmic divergence

A cubic expansion of the separation integral with an order-four
remainder gives an explicit error linear in the cutoff. The outer
tail only needs to be integrable above unit separation.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory Filter Topology
namespace DeGregorio.Flux

def defect (A : ℝ → ℝ) (c r : ℝ) := A r / r^4 - c / r

def logPart (A : ℝ → ℝ) (c : ℝ) :=
  (∫ r in (0 : ℝ)..1, defect A c r) + ∫ r in Ioi (1 : ℝ), A r / r^4

theorem tendsto_linear {F : ℝ → ℝ} {L C : ℝ}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, |F r - L| ≤ C*r) :
    Tendsto F (𝓝[>] 0) (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (show Tendsto (fun r => C*r) (𝓝[>] (0 : ℝ)) (𝓝 0) by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        ((continuousAt_id (x := (0 : ℝ))).const_mul C) (s := Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
  rw [norm_eq_abs]
  exact h r hr

theorem fourth_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => (r^4)⁻¹) (Ioi a) := by
  have ht := integrableOn_Ioi_rpow_of_lt (a := -(4 : ℝ)) (by norm_num) ha
  refine ht.congr_fun (fun x hx => ?_) measurableSet_Ioi
  change x ^ (-(4 : ℝ)) = _
  rw [rpow_neg (ha.trans (mem_Ioi.mp hx)).le, Real.rpow_ofNat]

theorem fourth_tail {A : ℝ → ℝ} {M a : ℝ} (ha : 0 < a)
    (hc : Continuous A) (hb : ∀ r, |A r| ≤ M) :
    IntegrableOn (fun r : ℝ => A r / r^4) (Ioi a) := by
  simp only [div_eq_mul_inv]
  exact (fourth_integrable ha).integrable.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [norm_eq_abs]; exact hb x))

structure Cubic (A : ℝ → ℝ) (c C : ℝ) : Prop where
  cont : Continuous A
  bound : ∀ r ∈ Ioc (0 : ℝ) 1, |A r - c*r^3| ≤ C*r^4
  tail : IntegrableOn (fun r : ℝ => A r / r^4) (Ioi 1)

namespace Cubic
variable {A : ℝ → ℝ} {c C : ℝ} (h : Cubic A c C)
include h

theorem regular {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : |defect A c r| ≤ C := by
  have hr' := hr.1
  rw [defect, show A r/r^4 - c/r = (A r - c*r^3)/r^4 by field_simp,
    abs_div, abs_of_pos (pow_pos hr' _), div_le_iff₀ (pow_pos hr' _)]
  exact h.bound r hr

theorem integrable : IntegrableOn (defect A c) (Ioc 0 1) := by
  have hm : ContinuousOn (defect A c) (Ioc 0 1) :=
    ((h.cont.continuousOn (s := Ioc (0 : ℝ) 1)).div (continuousOn_id.pow 4) (fun x hx => pow_ne_zero _ hx.1.ne')).sub
    (continuousOn_const.div continuousOn_id (fun x hx => hx.1.ne'))
  refine (integrableOn_const (μ := volume) (s := Ioc (0 : ℝ) 1) (C := C)
    (by simp)).integrable.mono' (hm.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_eq_abs]
  exact h.regular hx

theorem cutoff {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (∫ r in Ioi a, A r / r^4) - c * log (1/a) - logPart A c =
      -(∫ r in (0 : ℝ)..a, defect A c r) := by
  have h1 : IntervalIntegrable (fun r => A r / r^4) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha']
    exact h.cont.continuousOn.div (continuousOn_id.pow 4)
      (fun r hr => pow_ne_zero _ (ha.trans_le hr.1).ne')
  have hi : IntervalIntegrable (fun r : ℝ => r⁻¹) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha']
    exact continuousOn_id.inv₀ (fun r hr => (ha.trans_le hr.1).ne')
  have hh : (∫ r in a..1, (r : ℝ)⁻¹) = log (1/a) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := log) _ hi,
        log_div one_ne_zero ha.ne']
    rw [uIcc_of_le ha']
    exact fun r hr => hasDerivAt_log (ha.trans_le hr.1).ne'
  have hd : (∫ r in a..1, defect A c r) =
      (∫ r in a..1, A r / r^4) - c * log (1/a) := by
    simp only [defect, div_eq_mul_inv c]
    rw [intervalIntegral.integral_sub h1 (hi.const_mul c),
        intervalIntegral.integral_const_mul, hh]
  have h0 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
    (h.integrable.mono_set (Ioc_subset_Ioc le_rfl ha'))
  have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha').mpr
    (h.integrable.mono_set (Ioc_subset_Ioc ha.le le_rfl))
  have h3 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ha').mp h1
  have hdis : Disjoint (Ioc a 1) (Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  rw [← Ioc_union_Ioi_eq_Ioi ha', setIntegral_union hdis measurableSet_Ioi h3 h.tail,
    ← intervalIntegral.integral_of_le ha', logPart,
    ← intervalIntegral.integral_add_adjacent_intervals h0 h2, hd]
  ring

theorem estimate {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    |(∫ r in Ioi a, A r / r^4) - c * log (1/a) - logPart A c| ≤ C*a := by
  rw [h.cutoff ha.1 ha.2, abs_neg, ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq
    (by rw [sub_zero, abs_of_pos ha.1])
  rw [uIoc_of_le ha.1.le]
  intro x hx
  rw [norm_eq_abs]
  exact h.regular ⟨hx.1,hx.2.trans ha.2⟩

theorem limit : Tendsto (fun a => (∫ r in Ioi a, A r / r^4) - c * log (1/a))
    (𝓝[>] 0) (𝓝 (logPart A c)) :=
  tendsto_linear (fun _ ha => h.estimate ha)

end Cubic
end DeGregorio.Flux

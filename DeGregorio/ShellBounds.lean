module
public import DeGregorio.ShellWeights

/-! # A variable split of the interaction into two scales -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

structure Bounds (f g : ℝ → ℝ) (E U H M : ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  nf : ∀ r, 0 < r → 0 ≤ f r
  ng : ∀ r, 0 < r → 0 ≤ g r
  ne : 0 ≤ E
  nu : 0 ≤ U
  nh : 0 ≤ H
  nm : 0 ≤ M
  near : ∀ r ∈ Ioc (0:ℝ) 1, mass f r * mass g r ≤ E*r^4 + U*r^3*√r
  middle : ∀ r ∈ Ioc (0:ℝ) 1, mass f r * mass g r ≤ H*r^2
  far : ∀ r : ℝ, 1 < r → mass f r * mass g r ≤ M*r^2

theorem mass_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (mass f) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun _ t => f t) (hf.comp continuous_snd) continuous_id

theorem mass_nonneg {f : ℝ → ℝ} (hf : ∀ r, 0 < r → 0 ≤ f r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ mass f t := by
  rw [mass,intervalIntegral.integral_of_le ht]
  exact setIntegral_nonneg measurableSet_Ioc (fun _ hr => hf _ hr.1)

theorem low_nonneg (a t : ℝ) : 0 ≤ low a t :=
  indicator_nonneg (fun _ (h : _ ∈ Ioc 0 a) => rpow_nonneg h.1.le _) _

theorem high_nonneg (a t : ℝ) : 0 ≤ high a t :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) _

theorem block_nonneg (t : ℝ) : 0 ≤ block t :=
  indicator_nonneg (fun _ _ => zero_le_one) _

namespace Bounds
variable {f g : ℝ → ℝ} {E U H M : ℝ} (h : Bounds f g E U H M)
include h

theorem point {t : ℝ} (ht : 0 < t) (a : ℝ) : cost f g t ≤ envelope E U H M a t := by
  rw [cost,envelope,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he := mul_nonneg h.ne (block_nonneg t)
  have hu := mul_nonneg h.nu (low_nonneg a t)
  have hh := mul_nonneg h.nh (high_nonneg a t)
  have hm := mul_nonneg h.nm (high_nonneg 1 t)
  by_cases ht' : t ≤ 1
  · by_cases ha : t ≤ a
    · apply (mul_le_mul_of_nonneg_left (h.near t ⟨ht,ht'⟩) (inv_nonneg.mpr
        (show 0 ≤ t^4 by positivity))).trans
      refine le_trans ?_ ((le_add_of_nonneg_right hh).trans (le_add_of_nonneg_right hm))
      rw [block,indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,ht'⟩),low,
        indicator_of_mem (show t ∈ Ioc 0 a from ⟨ht,ha⟩),rpow_neg ht.le,← sqrt_eq_rpow]
      have hp := sqrt_pos.mpr ht
      apply le_of_eq
      field_simp
      linear_combination U * sq_sqrt ht.le
    have hi : high a t = (t^2)⁻¹ := indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge ha)) _
    have hl : (t^4)⁻¹ * (mass f t * mass g t) ≤ H * high a t := by
      rw [hi,inv_mul_le_iff₀ (by positivity)]
      exact (h.middle t ⟨ht,ht'⟩).trans_eq (by field_simp)
    linarith only [hl,he,hu,hm]
  have hi : high 1 t = (t^2)⁻¹ := indicator_of_mem (mem_Ioi.mpr (lt_of_not_ge ht')) _
  have hl : (t^4)⁻¹ * (mass f t * mass g t) ≤ M * high 1 t := by
    rw [hi,inv_mul_le_iff₀ (by positivity)]
    exact (h.far t (lt_of_not_ge ht')).trans_eq (by field_simp)
  linarith only [hl,he,hu,hh]

theorem split {a : ℝ} (ha : 0 < a) :
    Integrable (pair f g) quadrant ∧
      (∫ p, pair f g p ∂quadrant) ≤ 3*(E + 2*U*√a + H/a + M) := by
  obtain ⟨hi,he⟩ := envelope_integral ha E U H M
  have hm : Measurable (cost f g) := (measurable_const.mul (measurable_id.pow_const 4).inv).mul
    ((mass_cont h.cf).measurable.mul (mass_cont h.cg).measurable)
  have hj : Integrable (cost f g) ray := hi.mono' hm.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hu := (mem_Ioi.mp ht).le
    rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ cost f g t from mul_nonneg (by positivity)
      (mul_nonneg (mass_nonneg h.nf hu) (mass_nonneg h.ng hu)))]
    exact h.point ht a)
  obtain ⟨hk,hh⟩ := cubic h.cf h.cg h.nf h.ng hj
  refine ⟨hk,hh.trans ((integral_mono_ae hj hi ?_).trans_eq he)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact h.point ht a

end Bounds
end DeGregorio.Shell

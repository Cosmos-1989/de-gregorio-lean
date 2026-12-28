module
public import DeGregorio.RemainderIntegral

/-! # A sufficient differential inequality for the localized finite part -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


def corrected (F B : ℝ → ℝ) (s : ℝ) := F s - 99/100 * B s

def DifferentialBound (ρ : ℝ → ℝ) (T : ℝ) (g : ℝ → ℝ → ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ H A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
    ∃ d : ℝ → ℝ, IntervalIntegrable d volume 0 t ∧
      (∀ s ∈ Icc 0 t, HasDerivWithinAt E (d s) (Icc 0 t) s) ∧
      ∀ s ∈ Icc 0 t, d s ≤ A * (ρ s * L (ρ s)) + B*g (ρ t) s

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "R" => scaleAt w X c K₀ K₁

include b

theorem gain {g : ℝ → ℝ → ℝ} {E : ℝ → ℝ} (hg : Across R T g)
    (he : DifferentialBound R T g E) : ControlsAtTop R T E := by
  obtain ⟨D,C,hd,hc,hh⟩ := hg
  obtain ⟨H,A,B,ha,hb,h⟩ := he
  suffices aux : ControlsAtTop R T (fun t => E t - E 0) by
    exact (aux.add (constant b (E 0))).mono (fun _ _ => (sub_add_cancel ..).ge)
  refine ⟨max D H,A+B*C,hd.trans (le_max_left ..),add_nonneg ha (mul_nonneg hb hc),
    fun t ht hr => ?_⟩
  obtain ⟨hi,hi'⟩ := hh t ht ((le_max_left ..).trans hr)
  obtain ⟨d,hj,hd',hp⟩ := h t ht ((le_max_right ..).trans hr)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hd' s hs).continuousWithinAt)
    (fun s hs => (hd' s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hj
  have hu := ((cumulative b ht).1.intervalIntegrable_of_Icc (μ:=volume) ht.1).const_mul A
  have hm := intervalIntegral.integral_mono_on ht.1 hj (hu.add (hi.const_mul B)) hp
  rw [hf,intervalIntegral.integral_add hu (hi.const_mul B),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  rw [add_mul,mul_assoc B]
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (zero_le_one.trans (cost_one (large b ht)))) ha)
    (mul_le_mul_of_nonneg_left (hi'.trans (mul_le_mul_of_nonneg_left (base_le b ht) hc)) hb))

theorem localized {B : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hh : ∀ s ∈ Ico 0 T, B s ≤ info w X c s + C*log (K₀+norm3 (w s)))
    (he : ControlsAtTop R T (corrected (info w X c) B)) : Saved R T := by
  apply of_information b
  refine ((he.scale (by norm_num : (0:ℝ) ≤ 100)).add ((heights b).scale
    (show 0 ≤ 99*C by positivity))).mono (fun s hs => ?_)
  unfold corrected
  linarith only [hh s hs]

theorem contradiction {A Z : Finset ℝ} (h : Critical w u X T)
    (ha : ∀ i ∈ A, i ∈ exceptional w X T)
    (hz : ∀ i ∈ Z, i ∈ centers (w 0) (exceptional w X T))
    (proof : ∀ V, Controls w X T c K₀ K₁ Z V →
      ∃ B : ℝ → ℝ, ∃ C : ℝ, 0 ≤ C ∧
        (∀ s ∈ Ico 0 T, B s ≤ info w X c s + C*log (K₀+norm3 (w s))) ∧
        DifferentialBound R T (fun r s => error r (combined w X A s) (V s))
          (corrected (info w X c) B)) : False := by
  obtain ⟨V,hv,hg⟩ := payment b ha hz
  obtain ⟨B,C,hc,hh,he⟩ := proof V hv
  exact h.no_saving b (localized b hc hh (gain b hg he))

end DeGregorio.Closure

module
public import DeGregorio.FullRate

/-! # All fluxes at zeros are linear in the Fisher level -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def slopes (f : ℝ → ℝ) (c : ℝ) := ∑' x, Fisher.weight f (Ico c (c+2*π)) x

theorem slopes_nn (f : ℝ → ℝ) (c : ℝ) : 0 ≤ slopes f c :=
  tsum_nonneg (Fisher.weight_nonneg f _)

theorem flux_sum {f q : ℝ → ℝ} {c B : ℝ} (hf : SmoothDatum f) (hq : Continuous q)
    (hb : ∀ x, f x = 0 → q x ≤ B) :
    rootSum f c q ≤ slopes f c*B := by
  have h := weighted_sum hf (Ico_subset_Icc_self : Ico c (c+2*π) ⊆ Icc c (c+2*π)) hq
  have hi := (weight_sum hf (Ico_subset_Icc_self : Ico c (c+2*π) ⊆ Icc c (c+2*π))).mul_right B
  rw [slopes,← tsum_mul_right]
  apply h.tsum_le_tsum _ hi
  intro x
  by_cases hz : f x = 0
  · exact mul_le_mul_of_nonneg_left (hb x hz) (Fisher.weight_nonneg _ _ _)
  simp [Fisher.weight,hz]

variable {w u X : Field} {T c K₀ K₁ z t : ℝ} {Z : Finset ℝ}
    (h : RegularFlow w u X T) (hz : ∀ i ∈ Z, w 0 i = 0)
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
variable {R : ℝ} (hr : current w X c K₀ K₁ T ≤ R)

include h hc hk hb hr

theorem strain_price (i : ℝ) (hi : w 0 i = 0) : |dx u T (X T i)| ≤ 48*R := by
  have ht := h.uniform_levels hc hk hb T (right_mem_Icc.mpr h.time)
  have hh := h.final
  exact (ht.data.strain_zero (hh.hu.space_smooth.space T).continuous (hh.pu.space T)
    hh.strain.self_of_nhds ((h.zero_iff _).mpr hi)).trans
    (mul_le_mul_of_nonneg_left (ht.available.trans hr) (by norm_num))

theorem flux_control :
    rootSum (w T) (X T c) (dx u T) ≤ slopes (w 0) c*(48*R) := by
  have hq := (h.final.hu.space_smooth.space T).continuous
  rw [h.rootSum_transport hq]
  exact flux_sum h.profile_initial (hq.comp (h.final.smooth.space T).continuous)
    (fun x hx => (le_abs_self _).trans (strain_price h hc hk hb hr x hx))

include hz

theorem moment_flux_bound :
    -(∑ i ∈ Z, flux (w T) (u T) (X T i)) ≤
      Z.card * (96*supNorm (deriv (w 0))*R) := by
  have hn := sup_nonneg h.profile_initial.derivative
  have hp (i : ℝ) (hi : i ∈ Z) :
      -flux (w T) (u T) (X T i) ≤ 96*supNorm (deriv (w 0))*R := by
    apply (neg_le_abs _).trans
    rw [flux,h.root_slope (hz i hi),abs_mul,abs_mul,abs_of_pos two_pos]
    have hd := h.profile_initial.derivative
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (supNorm_bound hd.1.continuous hd.2 i) two_pos.le) (strain_price h hc hk hb hr i (hz i hi))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  simpa only [Finset.sum_neg_distrib,Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hp

end DeGregorio.Crossing

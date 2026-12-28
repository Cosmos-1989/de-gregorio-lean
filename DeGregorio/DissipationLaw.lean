module
public import DeGregorio.RootPayments

/-! # Cancellation of the signed work in the full-moment inequality -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def multiplicity (Z : Finset ℝ) := 8/π*(1+(Z.card:ℝ))

def boundaryCost (f : ℝ → ℝ) (c : ℝ) (Z : Finset ℝ) :=
  96*slopes f c+72*Z.card*supNorm (deriv f)+gap

theorem multiplicity_nn (Z : Finset ℝ) : 0 ≤ multiplicity Z := by
  unfold multiplicity
  positivity

theorem boundaryCost_nn {f : ℝ → ℝ} (hf : SmoothDatum f) (c : ℝ) (Z : Finset ℝ) :
    0 ≤ boundaryCost f c Z := by
  have := slopes_nn f c
  have := sup_nonneg hf.derivative
  have := gap_pos
  unfold boundaryCost
  positivity

theorem paid_sum (f u X : ℝ → ℝ) (Z : Finset ℝ) :
    gap * ∑ i ∈ Z, payment f u (X i) =
      3/4 * ∑ i ∈ Z, work f u (X i) - 8/π * ∑ i ∈ Z, central f (X i) := by
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_div_cancel₀ _ gap_pos.ne'

variable {w u X : Field} {T c K₀ K₁ z t : ℝ} {Z : Finset ℝ}
    (h : RegularFlow w u X T) (hz : ∀ i ∈ Z, w 0 i = 0)
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
variable {R : ℝ} (hr : current w X c K₀ K₁ T ≤ R)

include h

theorem balance_eq (c K₀ K₁ : ℝ) (Z : Finset ℝ) :
    drift w u X c Z T + gap * signal w u X c K₀ K₁ Z T =
      2 * rootSum (w T) (X T c) (dx u T) - 3/4 * (∑ i ∈ Z, flux (w T) (u T) (X T i)) +
      gap * current w X c K₀ K₁ T +
      8/π*(interaction (w T) - ∑ i ∈ Z, central (w T) (X T i)) := by
  have he := signed_rate h.profile_final
    (show SmoothDatum (dx u T) from ⟨h.final.hu.space_smooth.space T,h.final.pu.space T⟩)
    h.final.strain.self_of_nhds (X T c)
  rw [drift,he,Finset.sum_add_distrib,signal,mul_add gap,paid_sum]
  ring

include hz hc hk hb hr

theorem dissipation {A : Finset ℝ} {W : ℝ} (hw : 1 ≤ W)
    (sel : Selection (w T) (X T) Z A (X T c) W) :
    drift w u X c Z T + gap * signal w u X c K₀ K₁ Z T ≤
      boundaryCost (w 0) c Z*R + multiplicity Z*price (w T) (X T) A K₁ W R := by
  have hg := h.uniform_levels hc hk hb T (right_mem_Icc.mpr h.time)
  have he := compare hg hr hw sel
  rw [balance_eq h,multiplicity,boundaryCost]
  linarith only [flux_control h hc hk hb hr,moment_flux_bound h hz hc hk hb hr,
    mul_le_mul_of_nonneg_left hr gap_pos.le,mul_le_mul_of_nonneg_left he
      (show 0 ≤ 8/π by positivity)]

end DeGregorio.Crossing

module
public import DeGregorio.HighStrain
public import DeGregorio.FlatInterval

/-!
# Bounds independent of the terminal time

For a nonzero label the particle energy controls the solution up to
the first low strain value. Near a flat label with persistently high
strain the short-arc estimate plays the same role.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio
open Flat Flow

def initialQuotient (w u : Field) (x : ℝ) :=
  (dx u 0 x ^ 2 + w 0 x ^ 2 + Fourier.mean (w 0) ^ 2) / |w 0 x|

namespace RegularFlow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem nonzero_bound (ht : Short w T) {x : ℝ} (hx : w 0 x ≠ 0) :
    |w T (X T x)| ≤ initialQuotient w u x * exp 1 := by
  have hp := abs_pos.mpr hx
  apply h.first_low ht
  · rw [initialQuotient, le_div_iff₀ hp, ← sq, sq_abs]
    linarith only [sq_nonneg (dx u 0 x), sq_nonneg (Fourier.mean (w 0))]
  intro s hs hh
  rw [initialQuotient, le_div_iff₀ hp, mul_comm]
  exact (h.shrink hs).high_bound hh

theorem near_flat {L B z x : ℝ} (ht : Short w T)
    (hl : L ≤ 1) (hb : 0 < B) (hr : RadiusFor (w 0) (dx u 0) L B)
    (hz : Vanishes (w 0) z) (hq : high u X z T (2 * K w)) (hx : |x-z| ≤ L) :
    |w T (X T x)| ≤ max (supNorm (w 0)) B * exp 1 := by
  apply h.first_low ht
  · exact (jet_bound h.first.w_data x).trans (le_max_left _ _)
  intro s hs hq'
  have hf : high u X z s (2 * K w) := fun t h' => hq t (Icc_subset_Icc_right hs.2 h')
  apply le_trans _ (le_max_right _ _)
  rcases lt_trichotomy x z with he|he|he
  · rw [abs_of_neg (sub_neg.mpr he), neg_sub] at hx
    have hc := hr (h.shrink hs) rfl rfl (hs.2.trans ht.1) he hx (right_mem_Icc.mpr he.le)
      hz (fun t h' => ⟨hq' t h', hf t h'⟩)
    exact (hc s (right_mem_Icc.mpr hs.1) x (left_mem_Icc.mpr he.le)).2.2.trans
      (mul_le_of_le_one_right hb.le (pow_le_one₀ (sub_nonneg.mpr he.le) (hx.trans hl)))
  · rw [he, (h.shrink hs).advect, hz.zero, zero_mul, abs_zero]
    exact hb.le
  · rw [abs_of_pos (sub_pos.mpr he)] at hx
    have hc := hr (h.shrink hs) rfl rfl (hs.2.trans ht.1) he hx (left_mem_Icc.mpr he.le)
      hz (fun t h' => ⟨hf t h', hq' t h'⟩)
    exact (hc s (right_mem_Icc.mpr hs.1) x (right_mem_Icc.mpr he.le)).2.2.trans
      (mul_le_of_le_one_right hb.le (pow_le_one₀ (sub_nonneg.mpr he.le) (hx.trans hl)))

end RegularFlow
end DeGregorio

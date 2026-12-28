module
public import DeGregorio.FullRate

/-! # A linear endpoint bound tolerates repeated use of an arc -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def factor (S : ℝ) := 7+2*S^2+68*S
def margin (S K₁ : ℝ) (Z : Finset ℝ) := 1+K₁+Z.card*factor S

theorem information_abs {f : ℝ → ℝ} {c S K₀ K₁ R : ℝ} (g : LevelBounds f c S K₀ K₁)
    (hr : level f c K₀ K₁ ≤ R) :
    |information f c| ≤ (1+K₁)*R := by
  have hk := k_one g
  have hp := zero_lt_one.trans_le hk
  have hh := log_norm3 g.base f
  have hm := mass_ge f
  have hn := g.one.trans hr
  have hl : log (K₀+norm3 f) ≤ R := by linarith only [g.mass_log,hr,hm]
  have hv : 1+mass f ≤ level f c K₀ K₁ := by
    linarith only [g.mass_log,hh]
  have hi := g.one
  unfold level at hr hv hi
  rw [abs_le]
  constructor <;> linarith only [hr,hv,hi,hm,hn,mul_le_mul_of_nonneg_left hl hp.le,
    mul_nonneg hp.le (zero_le_one.trans hh),mul_nonneg hp.le (zero_le_one.trans hn)]

variable {w u X : Field} {T c K₀ K₁ z t : ℝ} {Z : Finset ℝ}
    (h : RegularFlow w u X T) (hz : ∀ i ∈ Z, w 0 i = 0)
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
variable {R : ℝ} (hr : current w X c K₀ K₁ T ≤ R)

include h hz hc hk hb hr

theorem balance_abs :
    |balance w X c Z T| ≤ margin (supNorm (deriv (w 0))) K₁ Z * R := by
  have g := h.uniform_levels hc hk hb T (right_mem_Icc.mpr h.time)
  have he := information_abs g hr
  have hi (i : ℝ) (hi : i ∈ Z) :
      |Moment.value (w T) (X T i)| ≤ factor (supNorm (deriv (w 0)))*R := by
    have ht := (g.hardy ((h.zero_iff i).mpr (hz _ hi))).2
    have hs := g.data.S_nonneg
    exact (le_max_left _ _).trans (ht.trans (mul_le_mul_of_nonneg_left hr
      (by positivity)))
  have hm := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hi)
  rw [Finset.sum_const,nsmul_eq_mul] at hm
  unfold balance total margin
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3/4)]
  linarith only [hm,he,abs_nonneg (∑ i ∈ Z, Moment.value (w T) (X T i))]

end DeGregorio.Crossing

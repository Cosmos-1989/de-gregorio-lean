module
public import DeGregorio.WorkTime
public import DeGregorio.BoostModulus

/-! # A continuous majorant of the ray energies from the signed gap -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher


def payment (f u : ℝ → ℝ) (z : ℝ) :=
  (3/4 * work f u z - 8/π * central f z)/gap

def signal (w u X : Field) (c K₀ K₁ : ℝ) (Z : Finset ℝ) (t : ℝ) :=
  current w X c K₀ K₁ t + ∑ i ∈ Z, payment (w t) (u t) (X t i)

theorem pays {f u : ℝ → ℝ} (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) {z : ℝ} (hz : f z = 0) :
    Boost.signal f z (payment f u z) := by
  have ht := strict hf hu hh hz
  have hn (ε) : 0 ≤ (Moment.energy (Moment.oriented ε f z)).toReal := ENNReal.toReal_nonneg
  intro ε he
  rw [payment,le_div_iff₀ gap_pos]
  rcases he with rfl|rfl
  · linarith only [ht,mul_nonneg gap_pos.le (hn (-1))]
  linarith only [ht,mul_nonneg gap_pos.le (hn 1)]

variable {w u X : Field} {T c K₀ K₁ z t : ℝ} {Z : Finset ℝ}
    (h : RegularFlow w u X T) (hz : ∀ i ∈ Z, w 0 i = 0)
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)

include h hz

theorem signal_bounds (ht : t ∈ Icc 0 T) (hg : 1 ≤ current w X c K₀ K₁ t) :
    current w X c K₀ K₁ t ≤ signal w u X c K₀ K₁ Z t ∧
    ∀ i ∈ Z, Boost.signal (w t) (X t i) (signal w u X c K₀ K₁ Z t) := by
  have e := h.holds _ ht
  have hp i hi := pays (h.shrink ht).profile_final (show SmoothDatum (u t) from
    ⟨e.hu.space _,e.pu _⟩) e.strain.self_of_nhds (((h.shrink ht).zero_iff i).mpr (hz i hi))
  have hn i hi : 0 ≤ payment (w t) (u t) (X t i) :=
    ENNReal.toReal_nonneg.trans (hp i hi 1 Moment.right)
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg hn),fun i hi ε he =>
    (hp i hi ε he).trans ?_⟩
  exact (Finset.single_le_sum hn hi).trans (le_add_of_nonneg_left (zero_le_one.trans hg))

theorem payment_cont (i : ℝ) (hi : i ∈ Z) :
    ContinuousOn (fun t => payment (w t) (u t) (X t i)) (Icc 0 T) :=
  ((continuousOn_const.mul (work_cont h (hz i hi))).sub
    (continuousOn_const.mul (central_cont h (hz i hi)))).div_const _

include hc hk in
theorem signal_cont (K₁ : ℝ) :
    ContinuousOn (signal w u X c K₀ K₁ Z) (Icc 0 T) := by
  apply ContinuousOn.add (h.current_cont hc hk K₁)
  exact continuousOn_finsetSum _ (payment_cont h hz)

end DeGregorio.Crossing

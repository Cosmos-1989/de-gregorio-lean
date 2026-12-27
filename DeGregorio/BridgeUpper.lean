module
public import DeGregorio.BracketSign

/-!
# The upper bound for a fixed pair

If the source vanishes around the right endpoint, the truncated
bracket is bounded by the punctured incoming kernel alone.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def piece (φ : ℝ → ℝ) (r a : ℝ) :=
  (Ray.puncture r a).indicator (fun s => φ s * Ray.rawPair r s)

theorem bridge_upper {φ : ℝ → ℝ} {a d r : ℝ}
    (hp : ∀ s, 0 ≤ φ s) (hg : ∀ s, |s| ≤ d → φ s = 0)
    (ha : 0 < a) (hd : a ≤ d) (hr : 4*a ≤ r) (s : ℝ) :
    φ s * bridge r a s / r^4 ≤ piece φ r a s := by
  by_cases h : |s| ≤ d
  · simp [piece,indicator,hg s h]
  rcases lt_abs.mp (hd.trans_lt (lt_of_not_ge h)) with hs|hs
  · by_cases hc : a < |s-r|
    · have he : s ∈ Ray.puncture r a := ⟨ha.trans hs,hc⟩
      rw [piece,indicator_of_mem he,mul_div_assoc,bridge_inside ha hs hc]
    have he : s ∉ Ray.puncture r a := fun hm => hc hm.2
    rw [piece,indicator_of_notMem he]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hp _) (bridge_deleted ha hr hs (le_of_not_gt hc)))
      (by positivity)
  have he : s ∉ Ray.puncture r a := fun hm => by
    have : 0 < s := hm.1
    linarith
  rw [piece,indicator_of_notMem he]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hp _) (bridge_left (by linarith) ha (by linarith)))
    (by positivity)

theorem piece_limit {φ : ℝ → ℝ} {a r : ℝ}
    (hi : IntegrableOn (fun s => φ s * Ray.rawPair r s) (Ray.puncture r a)) :
    Integrable (piece φ r a) ∧
    Tendsto (fun b => ∫ s in -b..b, piece φ r a s) atTop
      (𝓝 (∫ s in Ray.puncture r a, φ s * Ray.rawPair r s)) := by
  have hm := Ray.puncture_meas r a
  have hh : Integrable (piece φ r a) := (integrable_indicator_iff hm).mpr hi
  refine ⟨hh,?_⟩
  rw [← integral_indicator hm]
  exact intervalIntegral_tendsto_integral hh tendsto_neg_atTop_atBot tendsto_id

end DeGregorio.Line

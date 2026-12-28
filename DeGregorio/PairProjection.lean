module
public import DeGregorio.Arrangement

/-! # Projection of the full profiles onto lines of fixed separation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher Crossing


namespace Division
variable {ι : Type*} (d : Division ι) (g : ℝ → ℝ)

def projection (i j : ι) (r : ℝ) :=
  let h := d.gap (-1) i j
  if h < 1 then slice (Mixed.tensor (d.ray g (-1) i) (d.ray g 1 j) (Mixed.cubic h)) (r-h)
  else 0

end Division

namespace Arrangement

variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {E : Set ℝ}
    {W ε : ℝ} (h : Arrangement d f E W)
local notation "g" => core f E
include h

theorem strip_cont (i j : ι) (r : ℝ) : Continuous (d.orderedStrip g i j r) := by
  have hn := (h.masked left i).cont
  have hp := (h.masked right j).cont
  unfold Division.orderedStrip stripProduct
  split <;> fun_prop

theorem strip_nn (i j : ι) (r x : ℝ) : 0 ≤ d.orderedStrip g i j r x := by
  unfold Division.orderedStrip stripProduct
  split
  · exact mul_nonneg ((h.masked left i).positive _) ((h.masked right j).positive _)
  exact le_rfl

theorem projection_nn (i j : ι) (r : ℝ) : 0 ≤ d.projection g i j r := by
  simp only [Division.projection]
  split
  · apply setIntegral_nonneg measurableSet_Ioo
    intro x hx
    have ht := h.masked left i
    have hu := h.masked right j
    have ha := hx.1
    have hb := sub_pos.mpr hx.2
    have hg := d.gap_nn (-1) i j
    exact mul_nonneg (mul_nonneg (ht.positive _) (hu.positive _))
      (by unfold Mixed.cubic; positivity)
  exact le_rfl

theorem projection_int (i j : ι) :
    IntegrableOn (d.projection g i j) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), d.projection g i j r) = d.entry g (-1) i j Mixed.cubic := by
  unfold Division.projection
  by_cases hv : d.gap (-1) i j < 1
  · simp only [Division.entry,ite_eq_left hv,neg_neg]
    have hg := d.gap_nn (-1) i j
    exact shifted_slices hg ((Mixed.cubic_kernel hg).integral
      (h.admissible _ left i) (h.admissible _ right j))
  simp [Division.entry,hv]

theorem project_strip (i j : ι) {r : ℝ} (hr : 0 < r) :
    (∫ x in d.start..d.start+2*π, d.orderedStrip g i j r x)/r^3 ≤ d.projection g i j r := by
  by_cases hv : d.gap (-1) i j < 1
  · simp only [Division.projection,Division.orderedStrip,ite_eq_left hv]
    have hn := h.masked left i
    have hp := h.masked right j
    exact slice_dominates hn.cont hp.cont (fun _ h => d.ray_left h) (fun _ h => d.ray_left h)
      hn.positive hp.positive _ _ (le_add_of_nonneg_right two_pi_pos.le) hr _ _
  simp [Division.projection,Division.orderedStrip,hv]

end Arrangement
end DeGregorio.Local

module
public import DeGregorio.ProductShift
public import DeGregorio.CenterForms

/-! # The inverse cube on pairs separated by one specified zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment Crossing


def side (g : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) :=
  if p.2 < z ∧ z < p.1 then same (g p.2) (g p.1) / |p.1-p.2|^3 else 0

def sheet (g : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) := side g z p + side g z p.swap

theorem side_nn (g : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) : 0 ≤ side g z p := by
  unfold side
  split
  · exact div_nonneg (le_max_right ..) (by positivity)
  exact le_rfl

theorem sheet_nn (g : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) : 0 ≤ sheet g z p :=
  add_nonneg (side_nn ..) (side_nn ..)

theorem side_pull (g : ℝ → ℝ) (z : ℝ) :
    side g z ∘ rectangle z 1 z (-1) =
    (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)).indicator (wedge same g z) := by
  ext p
  simp only [Function.comp_apply,rectangle,place,one_mul,neg_one_mul,← sub_eq_add_neg,side,
    indicator,mem_prod,mem_Ioi]
  have he : z-p.2 < z ∧ z < z+p.1 ↔ 0 < p.1 ∧ 0 < p.2 := by
    simp [and_comm]
  simp only [he]
  split
  · rename_i h
    rw [show z+p.1-(z-p.2)=p.1+p.2 by ring,abs_of_pos (add_pos h.1 h.2)]
    rfl
  rfl

variable {g : ℝ → ℝ} {z x y : ℝ}

theorem side_int (hg : SmoothDatum g) (hz : g z = 0) :
    Integrable (side g z) plane ∧ (∫ p, side g z p ∂plane) = aligned g z := by
  have hm := rectangle_map right left z z
  have hb := rectangle_emb right left z z
  have hD : quadrant = plane.restrict (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := Measure.prod_restrict _ _
  have hd : MeasurableSet (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hi := same_int hg hz
  constructor
  · rw [← hm.integrable_comp_emb hb,side_pull,integrable_indicator_iff hd]
    rw [hD] at hi
    exact hi
  rw [← hm.integral_comp hb,show (fun p => side g z (rectangle z 1 z (-1) p)) =
      side g z ∘ rectangle z 1 z (-1) from rfl,side_pull,integral_indicator hd,
      aligned,(through_integral hi).2,hD]

theorem sheet_int (hg : SmoothDatum g) (hz : g z = 0) :
    Integrable (sheet g z) plane ∧ (∫ p, sheet g z p ∂plane) = 2 * aligned g z := by
  obtain ⟨hi,he⟩ := side_int hg hz
  refine ⟨hi.add hi.swap,?_⟩
  unfold sheet
  have hh : Integrable (fun p : ℝ × ℝ => side g z p.swap) plane := hi.swap
  rw [integral_add hi hh,integral_prod_swap,he,two_mul]

theorem straddled (h : z ∈ Ioo x y ∨ z ∈ Ioo y x) (g : ℝ → ℝ) :
    same (g x) (g y) / |x-y|^3 ≤ sheet g z (x,y) := by
  rcases h with h|h
  · apply le_add_of_nonneg_of_le (side_nn ..)
    change _ ≤ side g z (y,x)
    simp only [side,h.1,h.2,and_self,ite_true,abs_sub_comm x y,le_refl]
  apply le_add_of_le_of_nonneg _ (side_nn ..)
  simp only [side,h.1,h.2,and_self,ite_true,same,mul_comm,le_refl]

end DeGregorio.Local

module
public import DeGregorio.MoveWindows

/-! # Periodicity of the retained transitions on the lift -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Gaps Crossing


structure Pattern (f : ℝ → ℝ) (E : Set ℝ) : Prop where
  smooth : SmoothDatum f
  sparse : Sparse E
  period : ∀ x, x + 2*π ∈ E ↔ x ∈ E

namespace Pattern
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Pattern f E)

include p

theorem up_arc (h : (x,y) ∈ incident f E) :
    (x+2*π,y+2*π) ∈ incident f E := by
  refine ⟨?_,Or.imp ((p.period _).mpr) ((p.period _).mpr) h.2⟩
  simpa only [sub_neg_eq_add] using h.1.shift p.smooth.2.neg

theorem down_arc (h : (x,y) ∈ incident f E) :
    (x-2*π,y-2*π) ∈ incident f E := by
  refine ⟨h.1.shift p.smooth.2,Or.imp ?_ ?_ h.2⟩
  · intro hx
    rw [← p.period,sub_add_cancel]
    exact hx
  intro hy
  rw [← p.period,sub_add_cancel]
  exact hy

theorem repeat_end : x+2*π ∈ rightEnds f E ↔ x ∈ rightEnds f E := by
  constructor
  · rintro ⟨a,ha⟩
    have he := p.down_arc ha
    rw [add_sub_cancel_right] at he
    exact ⟨_,he⟩
  rintro ⟨a,ha⟩
  exact ⟨_,p.up_arc ha⟩

theorem repeat_principal : principal f E (x+2*π) ↔ principal f E x := by
  constructor
  · rintro ⟨l,r,h,hl,hr⟩
    exact ⟨_,_,p.down_arc h,by simpa using sub_lt_sub_right hl (2*π),
      by simpa using sub_lt_sub_right hr (2*π)⟩
  rintro ⟨l,r,h,hl,hr⟩
  exact ⟨_,_,p.up_arc h,add_lt_add_left hl _,add_lt_add_left hr _⟩

theorem repeat_sign (hx : x ∈ rightEnds f E) : arcSign f (x+2*π) = arcSign f x := by
  obtain ⟨l,hl⟩ := hx
  have h : SignArc f l x := hl.1
  have g : SignArc f (l+2*π) (x+2*π) := (p.up_arc hl).1
  rw [arcSign,arcSign,g.previous,h.previous,show (l+2*π+(x+2*π))/2 = (l+x)/2+2*π by ring,
    p.smooth.2 _]

theorem next_end (hx : x ∈ rightEnds f E) :
    IsLeast (rightEnds f E ∩ Ioi x) (successor (rightEnds f E) x) :=
  (ends_sparse p.smooth.2 p.sparse).next (p.repeat_end.mpr hx)
    (lt_add_of_pos_right _ two_pi_pos)

theorem repeat_orientation (hx : x ∈ rightEnds f E) :
    orientation f E (x+2*π) = orientation f E x := by
  have hl := p.next_end hx
  have hh : IsLeast (rightEnds f E ∩ Ioi (x+2*π)) (successor (rightEnds f E) x+2*π) := by
    refine ⟨⟨p.repeat_end.mpr hl.1.1,add_lt_add_left (mem_Ioi.mp hl.1.2) _⟩,?_⟩
    rintro v ⟨hv,he⟩
    have hm : v-2*π ∈ rightEnds f E := by rw [← p.repeat_end,sub_add_cancel]; exact hv
    exact le_sub_iff_add_le.mp (hl.2 ⟨hm,lt_sub_iff_add_lt.mpr he⟩)
  have he : successor (rightEnds f E) (x+2*π) = _ := hh.csInf_eq
  rw [orientation,orientation,he,p.repeat_sign hx,p.repeat_sign hl.1.1]

theorem repeat_kept : x+2*π ∈ retained f E ↔ x ∈ retained f E := by
  by_cases hx : x ∈ rightEnds f E
  · simp only [retained,mem_ofPred_eq,p.repeat_end,p.repeat_orientation hx]
  simp only [retained,mem_ofPred_eq,p.repeat_end,hx,false_and]

end Pattern
end DeGregorio.Local

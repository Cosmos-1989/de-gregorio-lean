module
public import DeGregorio.MarkedCycle

/-! # Disjoint assignment of all principal points to the upward transitions -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Gaps Crossing


namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Cycle f E a)

def left (i : p.Index) := previous (retained f E) i
def right (i : p.Index) := successor (retained f E) i

theorem leading (i : p.Index) : Neighbor (retained f E) (p.left i) i :=
  p.before (p.kept i)

theorem trailing (i : p.Index) : Neighbor (retained f E) i (p.right i) :=
  p.after (p.kept i)

theorem first (i : p.Index) : a ≤ p.left i :=
  (p.leading i).prior.2 ⟨p.start,(p.middle i).1⟩

theorem last (i : p.Index) : p.right i ≤ a+2*π :=
  (p.trailing i).later.2 ⟨p.finish,(p.middle i).2⟩

theorem order {i j : p.Index} (h : (i:ℝ) < j) : p.right i ≤ p.left j := by
  have he : p.right i ≤ j := (p.trailing i).later.2 ⟨p.kept j,h⟩
  have hl : p.right i < j := he.lt_of_ne (by
    intro hv
    have hn := p.opposite (p.trailing i)
    rw [hv,p.direction,p.direction] at hn
    norm_num at hn)
  exact (p.leading j).prior.2 ⟨(p.trailing i).right,hl⟩

theorem positive (i : p.Index) (hx : x ∈ Ioo (i:ℝ) (p.right i)) (hp : principal f E x) :
    0 < f x := by
  have ht := p.sign_inside (p.trailing i) hx hp
  rw [p.direction] at ht
  rcases lt_trichotomy 0 (f x) with h|h|h
  · exact h
  · rw [← h,sign_zero] at ht; norm_num at ht
  rw [sign_of_neg h] at ht; norm_num at ht

theorem negative (i : p.Index) (hx : x ∈ Ioo (p.left i) i) (hp : principal f E x) :
    f x < 0 := by
  have ht := p.sign_inside (p.leading i) hx hp
  have he := p.opposite (p.leading i)
  rw [p.direction] at he
  rcases lt_trichotomy (f x) 0 with h|h|h
  · exact h
  · rw [h,sign_zero] at ht; linarith only [ht,he]
  rw [sign_of_pos h] at ht; linarith only [ht,he]

theorem assign (hx : x ∈ Ioo a (a+2*π)) (hp : principal f E x) :
    ∃ i : p.Index, x ∈ Ioo (p.left i) i ∨ x ∈ Ioo (i:ℝ) (p.right i) := by
  obtain ⟨l,r,hi,ho⟩ := hp
  obtain ⟨v,w,h,hx',hl,hr⟩ := p.bracketing p.start hx (hi.1.interior x ho)
  rcases p.kinds h.left with hv|hv
  · have hw : orientation f E w = 1 := by rw [p.opposite h,hv]; norm_num
    have hm : w ∈ p.up := p.mark.mpr ⟨h.right,⟨hl.trans h.lt.le,hr⟩,hw⟩
    refine ⟨⟨w,hm⟩,Or.inl ?_⟩
    change x ∈ Ioo (previous (retained f E) w) w
    rwa [h.before]
  have hm : v ∈ p.up := p.mark.mpr ⟨h.left,⟨hl,h.lt.le.trans hr⟩,hv⟩
  refine ⟨⟨v,hm⟩,Or.inr ?_⟩
  change x ∈ Ioo v (successor (retained f E) v)
  rwa [h.after]

theorem unique {i j : p.Index} (hi : x ∈ Ioo (p.left i) (p.right i))
    (hj : x ∈ Ioo (p.left j) (p.right j)) : i = j := by
  apply Subtype.ext
  rcases lt_trichotomy (i:ℝ) j with h|h|h
  · exact (hj.1.not_ge (hi.2.le.trans (p.order h))).elim
  · exact h
  exact (hi.1.not_ge (hj.2.le.trans (p.order h))).elim

end Cycle
end DeGregorio.Local

module
public import DeGregorio.NeighborSigns

/-! # A period cut at a downward transition and marked at the upward transitions -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Gaps Crossing


namespace Pattern
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Pattern f E)

local notation "J" => retained f E

include p

theorem sign_inside (h : Neighbor J x y) (hz : z ∈ Ioo x y) (hp : principal f E z) :
    Real.sign (f z) = orientation f E x := by
  obtain ⟨l,hl⟩ := h.right.1
  have hg : SignArc f l y := hl.1
  obtain ⟨v,hv,hy⟩ := exists_between (max_lt hz.2 hg.length)
  have hm : v ∈ Ioo l y := ⟨(le_max_right ..).trans_lt hv,hy⟩
  have he : Real.sign (f z) = Real.sign (f v) := by
    by_contra hn
    obtain ⟨i,hi,h₁,h₂⟩ := changed p.smooth p.sparse hp ⟨l,y,hl,hm⟩
      ((le_max_left ..).trans_lt hv) hn
    exact h.empty i ⟨hz.1.trans h₁,h₂.trans hy⟩ hi
  have ho := (orientation_eq p.smooth p.sparse h.right (p.repeat_end.mpr h.right.1)
    (lt_add_of_pos_right _ two_pi_pos)).1
  linarith only [he,hg.sign p.smooth.1.continuous hm,ho,p.opposite h]

theorem bracketing (ha : a ∈ J) (hz : z ∈ Ioo a (a+2*π)) (hn : f z ≠ 0) :
    ∃ x y, Neighbor J x y ∧ z ∈ Ioo x y ∧ a ≤ x ∧ y ≤ a+2*π := by
  have hb := p.repeat_kept.mpr ha
  have hv := p.few.next hb hz.2
  have h := p.before hv.1.1
  have hm : previous J (successor J z) < z := by
    by_contra! hg
    rcases hg.eq_or_lt with he|he
    · rw [he] at hn
      exact hn (endpoint_zero h.left.1)
    exact h.lt.not_ge (hv.2 ⟨h.left,he⟩)
  exact ⟨_,_,h,⟨hm,hv.1.2⟩,h.prior.2 ⟨ha,hz.1.trans hv.1.2⟩,hv.2 ⟨hb,hz.2⟩⟩

end Pattern

structure Cycle (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) : Prop extends Pattern f E where
  start : a ∈ retained f E
  down : orientation f E a = -1

namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y : ℝ} (p : Cycle f E a)

def up : Finset ℝ :=
  ((p.few a (a+2*π)).toFinset).filter (fun x => orientation f E x = 1)

abbrev Index := ↥p.up

include p

theorem finish : a+2*π ∈ retained f E := p.repeat_kept.mpr p.start

theorem down_end : orientation f E (a+2*π) = -1 :=
  (p.repeat_orientation p.start.1).trans p.down

theorem mark : x ∈ p.up ↔
    x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1 := by
  simp only [up,Finset.mem_filter,Finite.mem_toFinset,mem_inter_iff,and_assoc]

theorem middle (i : p.Index) : (i:ℝ) ∈ Ioo a (a+2*π) := by
  obtain ⟨_,⟨hl,hr⟩,he⟩ := p.mark.mp i.property
  refine ⟨hl.lt_of_ne ?_,hr.lt_of_ne ?_⟩
  · intro h; rw [← h,p.down] at he; norm_num at he
  intro h; rw [h,p.down_end] at he; norm_num at he

theorem kept (i : p.Index) : (i:ℝ) ∈ retained f E := (p.mark.mp i.property).1

theorem direction (i : p.Index) : orientation f E i = 1 := (p.mark.mp i.property).2.2

end Cycle
end DeGregorio.Local

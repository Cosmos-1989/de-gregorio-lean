module
public import DeGregorio.MaskTransport
public import DeGregorio.OrientedMoment

/-! # The intervals meeting each center on one physical period -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


structure Division (ι : Type*) where
  start : ℝ
  lo : ι → ℝ
  mid : ι → ℝ
  hi : ι → ℝ
  first : ∀ i, start ≤ lo i
  last : ∀ i, hi i ≤ start+2*π
  lower : ∀ i, lo i < mid i
  upper : ∀ i, mid i < hi i
  separate : ∀ i j, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i

namespace Division
variable {ι : Type*} {f g : ℝ → ℝ} {x y r s ε L : ℝ} {i j : ι} (d : Division ι)

theorem range (i : ι) : d.mid i ∈ Ioo d.start (d.start+2*π) :=
  ⟨(d.first i).trans_lt (d.lower i),(d.upper i).trans_le (d.last i)⟩

theorem order (h : d.mid i < d.mid j) : d.hi i ≤ d.lo j := by
  rcases d.separate i j (fun he => h.ne (congrArg _ he)) with he|he
  · exact he
  exact (h.not_ge (((d.upper j).le.trans he).trans (d.lower i).le)).elim

theorem unique (hx : x ∈ Ioo (d.lo i) (d.hi i)) (hy : x ∈ Ioo (d.lo j) (d.hi j)) : i = j := by
  by_contra hn
  rcases d.separate i j hn with h|h
  · exact hy.1.not_ge (hx.2.le.trans h)
  exact hx.1.not_ge (hy.2.le.trans h)

def center (i : ι) := d.mid i - d.start

theorem center_mem (i : ι) : d.center i ∈ Icc 0 (2*π) :=
  ⟨sub_nonneg.mpr (d.range i).1.le,by unfold center; linarith only [(d.range i).2]⟩

def length (ε : ℝ) (i : ι) := if ε = 1 then d.hi i-d.mid i else d.mid i-d.lo i

theorem lengths (ε : ℝ) (i : ι) : d.length ε i ∈ Ioo 0 (2*π) := by
  unfold length
  split
  · exact ⟨sub_pos.mpr (d.upper i),by linarith only [d.last i,(d.range i).1]⟩
  exact ⟨sub_pos.mpr (d.lower i),by linarith only [d.first i,(d.range i).2]⟩

def ray (f : ℝ → ℝ) (ε : ℝ) (i : ι) (r : ℝ) :=
  if 0 < r ∧ r < d.length ε i then oriented ε f (d.mid i) r else 0

def Fits (f : ℝ → ℝ) : Prop :=
  (∀ i, f (d.lo i) = 0 ∧ f (d.mid i) = 0 ∧ f (d.hi i) = 0) ∧
  (∀ i, ∀ x ∈ Ioo (d.lo i) (d.mid i), f x ≤ 0) ∧
  (∀ i, ∀ x ∈ Ioo (d.mid i) (d.hi i), 0 ≤ f x) ∧
  (∀ x ∈ Ioo d.start (d.start+2*π), f x ≠ 0 → ∃ i, x ∈ Ioo (d.lo i) (d.hi i))

end Division

namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Cycle f E a)

def carried (Y : ℝ → ℝ) (h : StrictMono Y) (hl : ∀ x, Y (x+2*π) = Y x+2*π) :
    Division p.Index where
  start := Y a
  lo i := Y (p.left i)
  mid i := Y i
  hi i := Y (p.right i)
  first i := h.monotone (p.first i)
  last i := (h.monotone (p.last i)).trans_eq (hl a)
  lower i := h (p.leading i).lt
  upper i := h (p.trailing i).lt
  separate i j he := by
    rcases lt_or_gt_of_ne (show (i:ℝ) ≠ j from fun hv => he (Subtype.ext hv)) with ht|ht
    · exact Or.inl (h.monotone (p.order ht))
    exact Or.inr (h.monotone (p.order ht))

def moved {g Y : ℝ → ℝ} (h : Transport f g Y) : Division p.Index := p.carried Y h.inc h.lift

end Cycle
end DeGregorio.Local

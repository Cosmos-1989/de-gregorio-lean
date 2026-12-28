module
public import DeGregorio.PeriodPattern

/-! # Orienting the two neighbors of every retained label -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Gaps Crossing


def previous (S : Set ℝ) (x : ℝ) := sSup (S ∩ Iio x)

structure Neighbor (R : Set ℝ) (x y : ℝ) : Prop where
  left : x ∈ R
  right : y ∈ R
  lt : x < y
  empty : ∀ z ∈ Ioo x y, z ∉ R

namespace Neighbor

variable {R : Set ℝ} {x y z : ℝ} (h : Neighbor R x y)
include h

theorem prior : IsGreatest (R ∩ Iio y) x :=
  ⟨⟨h.left,h.lt⟩,fun v hv => le_of_not_gt fun ht => h.empty v ⟨ht,hv.2⟩ hv.1⟩

theorem later : IsLeast (R ∩ Ioi x) y :=
  ⟨⟨h.right,h.lt⟩,fun v hv => le_of_not_gt fun ht => h.empty v ⟨hv.2,ht⟩ hv.1⟩

theorem before : previous R y = x := h.prior.csSup_eq
theorem after : successor R x = y := h.later.csInf_eq

end Neighbor

namespace Pattern
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Pattern f E)

local notation "J" => retained f E

include p

theorem few : Sparse J :=
  fun a b => (ends_sparse p.smooth.2 p.sparse a b).subset (fun _ hz => ⟨hz.1.1,hz.2⟩)

theorem after (hx : x ∈ J) : Neighbor J x (successor J x) := by
  have h := p.few.next (p.repeat_kept.mpr hx) (lt_add_of_pos_right _ two_pi_pos)
  exact ⟨hx,h.1.1,h.1.2,fun _ hz hk => hz.2.not_ge (h.2 ⟨hk,hz.1⟩)⟩

theorem before (hx : x ∈ J) : Neighbor J (previous J x) x := by
  have h : x-2*π ∈ J := by rw [← p.repeat_kept,sub_add_cancel]; exact hx
  obtain ⟨y,hy,he⟩ := p.few.previous h hx (sub_lt_self _ two_pi_pos)
  have hn := p.after hy.1
  rw [he] at hn
  rwa [hn.before]

theorem kinds (hx : x ∈ J) :
    orientation f E x = -1 ∨ orientation f E x = 1 := by
  rw [(orientation_eq p.smooth p.sparse hx (p.repeat_end.mpr hx.1)
    (lt_add_of_pos_right _ two_pi_pos)).1]
  rcases arc_sign_cases p.smooth hx.1 with h|h <;> simp [h]

theorem opposite (h : Neighbor J x y) : orientation f E y = -orientation f E x :=
  alternate p.smooth p.sparse h.left h.right h.lt (p.repeat_end.mpr h.right.1)
    (lt_add_of_pos_right _ two_pi_pos) h.empty

theorem cut (h : (J).Nonempty) : ∃ a ∈ J, orientation f E a = -1 := by
  obtain ⟨x,hx⟩ := h
  rcases p.kinds hx with h|h
  · exact ⟨x,hx,h⟩
  exact ⟨_,(p.after hx).right,(p.opposite (p.after hx)).trans (by rw [h])⟩

end Pattern
end DeGregorio.Local

module
public import DeGregorio.ShiftedColumn
public import DeGregorio.Faces

/-! # At most one opposite ray contributes at a given source location -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed


theorem reverse_dir {ε : ℝ} (h : direction ε) : direction (-ε) := by
  rcases h with rfl|rfl
  · exact left
  simp only [neg_neg,right]

namespace Division

variable {ι : Type*} (d : Division ι) {g : ℝ → ℝ} {ε r s : ℝ} {i j k : ι}

def incoming (g : ℝ → ℝ) (ε : ℝ) (i j : ι) (s : ℝ) :=
  if d.gap ε i j < 1 then d.ray g (-ε) j (s-d.gap ε i j) else 0

theorem incoming_ne (h : d.incoming g ε i j s ≠ 0) :
    d.ray g (-ε) j (s-d.gap ε i j) ≠ 0 := by
  unfold incoming at h
  split at h
  · exact h
  contradiction

theorem opposite_position (he : direction ε) (i j : ι) (s : ℝ) :
    let x := place (d.mid i) ε (-s)
    let y := place (d.mid j) (-ε) (s-d.gap ε i j)
    y = x ∨ y = x + ε*(2*π) := by
  rcases he with rfl|rfl <;> norm_num [place,gap,center,directed] <;>
    split <;> first | left; ring1 | right; ring1

theorem incoming_value (he : direction ε) (hp : Function.Periodic g (2*π))
    (h : d.incoming g ε i j s ≠ 0) :
    d.incoming g ε i j s = flipped (oriented ε g (d.mid i)) s := by
  have hu := d.incoming_ne h
  have ha := d.opposite_position he i j s
  have hy : g (place (d.mid j) (-ε) (s-d.gap ε i j)) = g (place (d.mid i) ε (-s)) := by
    rcases ha with ha|ha
    · rw [ha]
    rw [ha]
    rcases he with rfl|rfl
    · rw [one_mul,hp]
    rw [neg_one_mul,← sub_eq_add_neg,hp.sub_eq]
  unfold incoming at *
  split at h
  · rw [ite_eq_left (by assumption),d.sample hu,hy,neg_mul]
    rfl
  contradiction

theorem incoming_unique (he : direction ε) (hj : d.incoming g ε i j s ≠ 0)
    (hk : d.incoming g ε i k s ≠ 0) : j = k := by
  have ha := d.point (reverse_dir he) (d.incoming_ne hj)
  have hb := d.point (reverse_dir he) (d.incoming_ne hk)
  have h₁ := d.interior ha
  have h₂ := d.interior hb
  have heq : place (d.mid j) (-ε) (s-d.gap ε i j) = place (d.mid k) (-ε) (s-d.gap ε i k) := by
    rcases d.opposite_position he i j s with h|h <;>
      rcases d.opposite_position he i k s with h'|h' <;> rw [h,h'] <;>
      rcases he with rfl|rfl <;> linarith only [h,h',h₁.1,h₁.2,h₂.1,h₂.2]
  rw [heq] at ha
  exact d.unique (d.enclosed ha) (d.enclosed hb)

end Division
end DeGregorio.Local

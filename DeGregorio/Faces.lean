module
public import DeGregorio.CompactRays
public import DeGregorio.ProductShift

/-! # The two disjoint sides of a marked interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment


namespace Division
variable {ι : Type*} {f g : ℝ → ℝ} {x y r s ε L : ℝ} {i j : ι} (d : Division ι)

def face (ε : ℝ) (i : ι) := if ε = 1 then Ioo (d.mid i) (d.hi i) else Ioo (d.lo i) (d.mid i)

theorem face_right (i : ι) : d.face 1 i = Ioo (d.mid i) (d.hi i) := ite_eq_left rfl

theorem face_left (i : ι) : d.face (-1) i = Ioo (d.lo i) (d.mid i) :=
  ite_eq_right (by norm_num)

theorem enclosed (hx : x ∈ d.face ε i) : x ∈ Ioo (d.lo i) (d.hi i) := by
  unfold face at hx
  split at hx
  · exact ⟨(d.lower i).trans hx.1,hx.2⟩
  exact ⟨hx.1,hx.2.trans (d.upper i)⟩

theorem interior (hx : x ∈ d.face ε i) : x ∈ Ioo d.start (d.start+2*π) :=
  ⟨(d.first i).trans_lt (d.enclosed hx).1,(d.enclosed hx).2.trans_le (d.last i)⟩

theorem on_face (he : direction ε) :
    place (d.mid i) ε r ∈ d.face ε i ↔ r ∈ Ioo 0 (d.length ε i) := by
  rcases he with rfl|rfl
  · rw [d.face_right,place,length]
    simp only [ite_true,one_mul,mem_Ioo]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  rw [d.face_left,place,length]
  norm_num
  constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

theorem point (he : direction ε) (hr : d.ray f ε i r ≠ 0) :
    place (d.mid i) ε r ∈ d.face ε i :=
  (d.on_face he).mpr (d.ray_ne hr)

theorem sample (hr : d.ray f ε i r ≠ 0) :
    d.ray f ε i r = ε * f (place (d.mid i) ε r) := d.ray_inside (d.ray_ne hr)

theorem middle_cut (hx : x ∈ d.face ε i) (hy : y ∉ d.face ε i)
    (hf : d.Fits f) (hz : f y ≠ 0) :
    ∃ z, (z = d.lo i ∨ z = d.mid i ∨ z = d.hi i) ∧ (z ∈ Ioo x y ∨ z ∈ Ioo y x) := by
  have hh : ∀ a b, x ∈ Ioo a b → y ∉ Ioo a b → f a = 0 → f b = 0 →
      a ∈ Ioo y x ∨ b ∈ Ioo x y := by
    intro a b ha hb h₁ h₂
    rcases le_or_gt y a with hy|hy
    · exact .inl ⟨hy.lt_of_ne (by rintro rfl; exact hz h₁),ha.1⟩
    exact .inr ⟨ha.2,(le_of_not_gt fun e => hb ⟨hy,e⟩).lt_of_ne
      (by rintro rfl; exact hz h₂)⟩
  unfold face at hx hy
  split at hx <;> rename_i h
  · rw [ite_eq_left h] at hy
    rcases hh _ _ hx hy (hf.1 i).2.1 (hf.1 i).2.2 with h|h
    · exact ⟨_,.inr (.inl rfl),.inr h⟩
    exact ⟨_,.inr (.inr rfl),.inl h⟩
  rw [ite_eq_right h] at hy
  rcases hh _ _ hx hy (hf.1 i).1 (hf.1 i).2.1 with h|h
  · exact ⟨_,.inl rfl,.inr h⟩
  exact ⟨_,.inr (.inl rfl),.inl h⟩

end Division
end DeGregorio.Local

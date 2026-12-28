module
public import DeGregorio.ExteriorDensity

/-! # A separating zero controls the inverse cube on both exterior rays -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


namespace Division

variable {ι : Type*} {d : Division ι} {g : ℝ → ℝ} {ε η r s A : ℝ} {i : ι}
    {G : ℝ × ℝ → ℝ}

def shifted (d : Division ι) (G : ℝ × ℝ → ℝ) (ε : ℝ) (i : ι) (η : ℝ) :=
  G ∘ rectangle (d.mid i) ε (d.mid i) (ε*η)

theorem Separation.outside_le (h : d.Separation g G A)
    (he : direction ε) (ha : direction η) (hs : 0 < s) (hu : s ≤ 8*π)
    (hv : d.ray g ε i r ≠ 0) (hp : d.outside g ε i η s ≠ 0) :
    d.ray g ε i r * d.outside g ε i η s / |r-η*s|^3 ≤ d.shifted G ε i η (r,s) := by
  have hh : η*s ∉ Ioo 0 (d.length ε i) := fun ht => hp (d.outside_zero ht)
  have hm : place (d.mid i) ε (η*s) ∉ d.face ε i := fun hx => hh ((d.on_face he).mp hx)
  have hl : |place (d.mid i) ε (η*s)-d.mid i| ≤ 8*π := by
    rw [place,add_sub_cancel_left,abs_mul,unit_sign he,abs_mul,unit_sign ha,
      abs_of_pos hs,one_mul,one_mul]
    exact hu
  have hx := h.source he hv hm hl
  rw [outside,d.ray_outside hh,sub_zero]
  simp only [shifted,Function.comp_apply,rectangle,place,mul_assoc,oriented] at hx ⊢
  rw [turn_gap he] at hx
  exact hx

end Division
end DeGregorio.Local

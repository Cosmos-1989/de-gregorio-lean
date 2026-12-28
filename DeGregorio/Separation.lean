module
public import DeGregorio.CrossingSum
public import DeGregorio.Faces

/-! # A single inverse-cube majorant for every nonlocal source -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment Crossing


namespace Division
variable {ι : Type*} {f g : ℝ → ℝ} {x y r s ε L : ℝ} {i j : ι} (d : Division ι)

structure Separation (f : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (A : ℝ) : Prop where
  fits : d.Fits f
  nn : ∀ p, 0 ≤ G p
  integrable : Integrable G plane
  bound : (∫ p, G p ∂plane) ≤ A
  covers : ∀ i ε x, x ∈ d.face ε i → ∀ y, y ∉ d.face ε i →
    |y - d.mid i| ≤ 8*π → 0 < f x * f y → f x * f y / |x-y|^3 ≤ G (x,y)

variable {d} {G : ℝ × ℝ → ℝ} {A : ℝ} (h : d.Separation f G A)
include h

theorem Separation.translated_bound (x y : ℝ) (he : direction ε)
    {σ : ℝ} (hs : direction σ) :
    Integrable (G ∘ rectangle x ε y σ) quadrant ∧
      (∫ p, G (rectangle x ε y σ p) ∂quadrant) ≤ A := by
  obtain ⟨h₁,h₂⟩ := translated he hs h.integrable h.nn x y
  exact ⟨h₁,h₂.trans h.bound⟩

theorem Separation.source (he : direction ε) (hr : d.ray f ε i r ≠ 0)
    (hy : y ∉ d.face ε i) (hu : |y-d.mid i| ≤ 8*π) :
    d.ray f ε i r * max (ε*f y) 0 / |place (d.mid i) ε r-y|^3 ≤
      G (place (d.mid i) ε r,y) := by
  rcases le_total (ε*f y) 0 with hl|hl
  · rw [max_eq_right hl,mul_zero,zero_div]
    exact h.nn _
  have hd : 0 < d.ray f ε i r := (h.fits.nonneg he i r).lt_of_ne (Ne.symm hr)
  have hv : d.ray f ε i r * (ε*f y) = f (place (d.mid i) ε r) * f y := by
    rw [d.sample hr,mul_mul_mul_comm,show ε*ε = 1 by rcases he with rfl|rfl <;> norm_num,one_mul]
  rw [max_eq_left hl,hv]
  rcases hl.eq_or_lt with hz|hz
  · rw [← hv,← hz,mul_zero,zero_div]; exact h.nn _
  exact h.covers i ε _ (d.point he hr) y hy hu (hv ▸ mul_pos hd hz)

end Division

namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Cycle f E a)

variable {g Y : ℝ → ℝ} (h : Transport f g Y)

theorem cuts {i : p.Index} {ε : ℝ} (hx : x ∈ (p.moved h).face ε i)
    (hy : y ∉ (p.moved h).face ε i) (hn : core g (Y '' E) y ≠ 0) :
    ∃ z ∈ retained f E, Y z ∈ Ioo x y ∨ Y z ∈ Ioo y x := by
  obtain ⟨z,he,hs⟩ := (p.moved h).middle_cut hx hy (p.fits h) hn
  rcases he with rfl|rfl|rfl
  · exact ⟨_,(p.leading i).left,hs⟩
  · exact ⟨_,p.kept i,hs⟩
  exact ⟨_,(p.trailing i).right,hs⟩

theorem guarded (hz : ∀ i ∈ E, f i = 0) :
    (p.moved h).Separation (core g (Y '' E)) (majorant2 g Y p.active)
      (2*∑ i ∈ p.active, aligned g (Y i)) := by
  obtain ⟨hi,he⟩ := majorant_int (Y:=Y) (A:=p.active) h.smooth (fun i hi =>
    (h.roots _).mpr (hz i (p.active_kind i hi)))
  refine ⟨p.fits h,majorant_nn _ _ _,hi,he.le,?_⟩
  intro i ε x hx y hy hu hp
  obtain ⟨z,hz,hk⟩ := p.cuts h hx hy (right_ne_zero_of_mul hp.ne')
  refine p.distinct h ?_ ?_ hz hk hp
  · have hc : x ∈ Ioo (Y a) (Y a+2*π) := (p.moved h).interior hx
    constructor <;> linarith only [hc.1,hc.2,pi_pos]
  have hc : (p.moved h).mid i ∈ Ioo (Y a) (Y a+2*π) := (p.moved h).range i
  constructor <;> linarith only [hc.1,hc.2,(abs_le.mp hu).1,(abs_le.mp hu).2]

end Cycle
end DeGregorio.Local

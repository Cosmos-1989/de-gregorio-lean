module
public import DeGregorio.TipFamily
public import DeGregorio.BandProfile

/-! # Comparison with the affine profile using two Jacobians -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

theorem secant_error {F t s τ A B H : ℝ} (hp : 0 < H) (hs : 0 < s) (ht : 0 ≤ τ)
    (ha : 0 < A) (hA : A ≤ 2*H) (hB : H/2 ≤ B)
    (hclose : |B-A| ≤ τ/8*H) (hf : |F+s*t| ≤ s*τ/16*|t|) :
    |F*A + s*(B*t)| ≤ s/2*τ*|B*t| := by
  have hb : 0 < B := by linarith
  rw [show F*A+s*(B*t) = (F+s*t)*A + (B-A)*(s*t) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul s,abs_mul B,abs_of_pos ha,abs_of_pos hb,abs_of_pos hs]
  have h₁ := mul_le_mul hf hA ha.le (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hclose (show 0 ≤ s*|t| by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hB (show 0 ≤ s*τ*|t| by positivity)
  linarith only [h₁,h₂,h₃]

variable {w u X : Field} {T z r a s τ : ℝ} {f v : ℝ → ℝ}

theorem transport_error (h : RegularFlow w u X T)
    (b : Band X T z a) (hr : 2*r ≤ dx X T z*a)
    (hs : 0 < s) (ht : 0 ≤ τ)
    (hc : ∀ y, |y-z| ≤ a → |dx X T y-dx X T z| ≤ τ/16 * dx X T z)
    (he : ∀ y, |y-z| ≤ a → |f y+s*(y-z)| ≤ s*τ/16*|y-z|)
    (hv : ∀ y, |y-z| ≤ a → v (X T y) = f y * dx X T y) :
    ∀ x, |x-X T z| ≤ r → |v x+s*(x-X T z)| ≤ s/2*τ*|x-X T z| := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := b.covers h (hx.trans (by linarith only [hr]))
  obtain ⟨c,hc',hh⟩ := h.label_secant z y
  have h₀ := (RegularFlow.inner_label hc').trans hy
  have hx' := right_mem_Icc.mpr h.time
  rw [hv y hy,hh]
  refine secant_error (h.jac_pos z) hs ht (h.jac_pos y)
    (b.bound T hx' y hy).2 (b.bound T hx' c h₀).1 ?_ (he y hy)
  have hu := abs_sub_le (dx X T c) (dx X T z) (dx X T y)
  rw [abs_sub_comm (dx X T z) (dx X T y)] at hu
  linarith only [hu,hc c h₀,hc y hy]

end DeGregorio.Material

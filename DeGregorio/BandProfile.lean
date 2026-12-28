module
public import DeGregorio.MaterialBand
public import DeGregorio.TubeMass

/-! # Transport of signed linear bounds through a material band -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

variable {w u X : Field} {T z r B γ σ : ℝ} {f v : ℝ → ℝ}

def Steep (f : ℝ → ℝ) (z r γ σ : ℝ) :=
  ∀ y, |y-z| ≤ r → γ*(y-z)^2 ≤ σ*f y*(y-z)

def Linear (f : ℝ → ℝ) (z r B : ℝ) :=
  ∀ y, |y-z| ≤ r → |f y| ≤ B*|y-z|

theorem Steep.core (h : Steep f z r γ σ) (hc : Continuous f) (hz : f z = 0)
    (hg : 0 < γ) (hp : Moment.direction σ) {a : ℝ} (ha : 0 < a) (hr : 4*a ≤ r) :
    Tube.Core (Tube.current f z) a γ σ := by
  refine ⟨hc.comp (continuous_const.add continuous_id),ha,hg,hp,?_,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with he|he
    · simp [Tube.current,← he,hz]
    have hv : |z+σ*t-z| ≤ r := by
      rw [add_sub_cancel_left,abs_mul,abs_of_pos he]
      rcases hp with rfl|rfl <;> simpa using ht.2.trans hr
    have hl := h _ hv
    rw [add_sub_cancel_left] at hl
    unfold Tube.current
    apply le_of_mul_le_mul_right _ he
    rcases hp with rfl|rfl <;> linarith only [hl]
  intro t ht
  rcases ht.1.eq_or_lt with he|he
  · simp [Tube.current,← he,hz]
  have hv : |z+ -(σ*t)-z| ≤ r := by
    rw [add_sub_cancel_left,abs_neg,abs_mul,abs_of_pos he]
    rcases hp with rfl|rfl <;> simpa using ht.2.trans hr
  have hl := h _ hv
  rw [add_sub_cancel_left] at hl
  unfold Tube.current
  apply le_of_mul_le_mul_right _ he
  rcases hp with rfl|rfl <;> linarith only [hl]

namespace Band
variable (b : Band X T z r) (h : RegularFlow w u X T)
include b h

theorem ratio {y a : ℝ} (hy : |y-z| ≤ r) (ha : |a-z| ≤ r) :
    dx X T y ≤ 4 * dx X T a := by
  have ht := right_mem_Icc.mpr h.time
  linarith only [(b.bound T ht y hy).2,(b.bound T ht a ha).1]

theorem linear (hv : ∀ y, |y-z| ≤ r → v (X T y) = f y * dx X T y)
    (hb : 0 ≤ B) (hf : Linear f z r B) :
    Linear v (X T z) (dx X T z / 2 * r) (4*B) := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := b.covers h hx
  obtain ⟨a,ha,he⟩ := h.label_dist z y
  rw [hv y hy,abs_mul,abs_of_pos (h.jac_pos _),he]
  exact (mul_le_mul (hf y hy) (b.ratio h hy ((RegularFlow.inner_label ha).trans hy))
    (h.jac_pos _).le (by positivity)).trans_eq (by ring)

theorem steep (hv : ∀ y, |y-z| ≤ r → v (X T y) = f y * dx X T y)
    (hg : 0 < γ) (hf : Steep f z r γ σ) :
    Steep v (X T z) (dx X T z / 2 * r) (γ/4) σ := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := b.covers h hx
  obtain ⟨a,ha,he⟩ := h.label_secant z y
  have hd := b.ratio h ((RegularFlow.inner_label ha).trans hy) hy
  have hp := h.jac_pos a
  have hq := h.jac_pos y
  rw [hv y hy,he]
  have h₁ := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ γ*(y-z)^2*dx X T a by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (hf y hy)
    (show 0 ≤ dx X T y*dx X T a by positivity)
  linarith only [h₁,h₂]

end Band
end DeGregorio.Material

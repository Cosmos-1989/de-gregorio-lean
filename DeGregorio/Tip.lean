module
public import DeGregorio.OrderedPart

/-! # Triangular lower bounds near individual downward crossings -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

def ramp (ρ r : ℝ) := max (1-√r/√ρ) 0

/-- A signed approximation with a shrinking error. Only a local
estimate is required, and each crossing has its own radius. -/
structure Tip (f : ℝ → ℝ) (z s ρ : ℝ) : Prop where
  pos : 0 < s
  length : 0 < ρ
  bound : ∀ r ∈ Ioc 0 ρ, ∀ x, |x-z| ≤ r →
    |f x+s*(x-z)| ≤ s/2*(√r/√ρ)*|x-z|

variable {f : ℝ → ℝ} {z s ρ x r : ℝ}

theorem ramp_nonneg (ρ r : ℝ) : 0 ≤ ramp ρ r := le_max_right _ _

theorem ramp_zero (h : 0 < ρ) (he : ρ ≤ r) : ramp ρ r = 0 :=
  max_eq_right (sub_nonpos.mpr ((one_le_div (sqrt_pos.mpr h)).mpr (sqrt_le_sqrt he)))

namespace Tip
variable (h : Tip f z s ρ)
include h

theorem copy {y : ℝ} (hy : CopyOf z y) (hp : Function.Periodic f (2*π)) :
    Tip f y s ρ := by
  rcases hy with rfl|rfl
  · exact h
  refine ⟨h.pos,h.length,fun r hr x hx => ?_⟩
  rw [show x - (z+2*π) = x-2*π-z by ring] at hx ⊢
  nth_rw 1 [← hp.sub_eq x]
  exact h.bound r hr _ hx

theorem left (hr : r ∈ Ioc 0 ρ) (hx : x ≤ z) (he : z-x ≤ r) :
    s*(1-(√r/√ρ)/2)*(z-x) ≤ f x := by
  have he' := h.bound r hr x (by rwa [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx)])
  rw [abs_sub_comm x z,abs_of_nonneg (sub_nonneg.mpr hx)] at he'
  linarith only [(abs_le.mp he').1]

theorem right (hr : r ∈ Ioc 0 ρ) (hx : z ≤ x) (he : x-z ≤ r) :
    s*(1-(√r/√ρ)/2)*(x-z) ≤ -f x := by
  have he' := h.bound r hr x (by rwa [abs_of_nonneg (sub_nonneg.mpr hx)])
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at he'
  linarith only [(abs_le.mp he').2]

theorem factor (hr : r ∈ Ioc 0 ρ) : 0 < s*(1-(√r/√ρ)/2) := by
  have hs := (div_le_one (sqrt_pos.mpr h.length)).mpr (sqrt_le_sqrt hr.2)
  exact mul_pos h.pos (by linarith)

theorem zero : f z = 0 := by
  have he := h.bound ρ ⟨h.length,le_rfl⟩ z (by simpa using h.length.le)
  simpa using he

theorem unique (hx : |x-z| ≤ ρ) (hf : f x = 0) : x = z := by
  have hr : ρ ∈ Ioc (0:ℝ) ρ := ⟨h.length,le_rfl⟩
  rcases lt_trichotomy x z with hx'|hx'|hx'
  · have he := h.left hr hx'.le (by linarith [(abs_le.mp hx).1])
    exact absurd hf (ne_of_gt ((mul_pos (h.factor hr) (sub_pos.mpr hx')).trans_le he))
  · exact hx'
  have he := h.right hr hx'.le ((abs_le.mp hx).2)
  rw [hf,neg_zero] at he
  exact absurd he (not_le.mpr (mul_pos (h.factor hr) (sub_pos.mpr hx')))

theorem triangle (hr : r ∈ Ioc 0 ρ) (hx : z ∈ Ioo x (x+r)) :
    s^2*ramp ρ r*((z-x)*(x+r-z)) ≤ pair f r x := by
  have ht := (div_le_one (sqrt_pos.mpr h.length)).mpr (sqrt_le_sqrt hr.2)
  have h₁ := (h.left hr hx.1.le (by linarith [hx.2])).trans (le_max_left _ 0)
  have h₂ := (h.right hr hx.2.le (by linarith [hx.1])).trans (le_max_left _ 0)
  have hv := h.factor hr
  refine le_trans ?_ (mul_le_mul h₁ h₂ (mul_nonneg hv.le (sub_nonneg.mpr hx.2.le)) (le_max_right _ _))
  rw [ramp,max_eq_left (sub_nonneg.mpr ht)]
  have hh : 0 ≤ s^2*(z-x)*(x+r-z) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.1.le)) (sub_nonneg.mpr hx.2.le)
  linarith only [mul_nonneg hh (sq_nonneg (√r/√ρ))]

end Tip
end DeGregorio.Flux

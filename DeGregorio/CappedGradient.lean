module
public import DeGregorio.FisherBudget

/-!
# Recovering the gradient from the capped density

If the cap is active then descent reaches a zero within distance
|f'|/(2B), so the derivative there is at least half as large.
The error in the gradient bounds therefore involves only root slopes.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

structure Control (f : ℝ → ℝ) (B c S : ℝ) : Prop where
  smooth : SmoothDatum f
  profile : Flux.Profile f B
  root : f c = 0
  slopes : ∀ x, f x = 0 → |deriv f x| ≤ S

namespace Control
variable {f : ℝ → ℝ} {B c S : ℝ} (h : Control f B c S)
include h

theorem S_nonneg : 0 ≤ S := (abs_nonneg _).trans (h.slopes c h.root)

theorem nonneg : 0 ≤ budget f B c := budget_nonneg h.smooth h.profile h.root

theorem deriv_cont : Continuous (deriv f) := h.smooth.derivative.1.continuous

theorem near_zero (x : ℝ) (he : 4*B < density f x) : |deriv f x| ≤ 2*S := by
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := roots_outside h.smooth.2 h.root x x
  have hn : f x ≠ 0 := by
    intro hx
    rw [density,hx,abs_zero,div_zero] at he
    linarith [h.profile.pos]
  obtain ⟨a,b,_,_,ha,hx⟩ := enclosing_arc h.profile.diff.continuous hl hr ⟨h₁,h₂⟩ hn
  rcases ha.close_endpoint h.profile hx he with hp|hp
  · have hi := (abs_sub_abs_le_abs_sub (deriv f x) (deriv f a)).trans (h.profile.lip x a)
    rw [abs_of_pos (sub_pos.mpr hx.1)] at hi
    linarith only [hi,hp,h.slopes a ha.left]
  have hi := (abs_sub_abs_le_abs_sub (deriv f x) (deriv f b)).trans (h.profile.lip x b)
  rw [abs_of_neg (sub_neg.mpr hx.2),neg_sub] at hi
  linarith only [hi,hp,h.slopes b ha.right]

theorem gradient_cases (x : ℝ) :
    |deriv f x| ≤ 2*S ∨ (deriv f x)^2 = |f x| * capped f B x := by
  by_cases hx : f x = 0
  · exact Or.inl ((h.slopes _ hx).trans (by linarith [h.S_nonneg]))
  rcases le_or_gt (density f x) (4*B) with he|he
  · right
    rw [capped,min_eq_left he,density,mul_div_cancel₀ _ (abs_ne_zero.mpr hx)]
  exact Or.inl (h.near_zero x he)

theorem square (x : ℝ) : (deriv f x)^2 ≤ |f x| * capped f B x + 4*S^2 := by
  rcases h.gradient_cases x with he|he
  · have hv := mul_nonneg (abs_nonneg (f x)) (capped_nonneg f h.profile.pos.le x)
    have hm := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hm
    linarith only [hm,hv]
  exact he.le.trans (le_add_of_nonneg_right (by positivity))

theorem young (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    2*t * |deriv f x| ≤ t^2 * |f x| + capped f B x + 4*t*S := by
  have hn := capped_nonneg f h.profile.pos.le x
  have hs := h.S_nonneg
  rcases h.gradient_cases x with he|he
  · linarith only [mul_le_mul_of_nonneg_left he ht,hn,mul_nonneg (sq_nonneg t) (abs_nonneg (f x))]
  have hm : (2*t * |deriv f x|)^2 ≤ (t^2 * |f x| + capped f B x)^2 := by
    rw [mul_pow,sq_abs,he]
    nlinarith only [sq_nonneg (t^2 * |f x| - capped f B x)]
  exact (le_of_sq_le_sq hm (by positivity)).trans (le_add_of_nonneg_right (by positivity))

end Control
end DeGregorio.Fisher

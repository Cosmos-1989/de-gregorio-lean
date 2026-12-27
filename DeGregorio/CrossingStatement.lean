module
public import DeGregorio.BoundaryFlux

/-!
# Uniform weighted expansion over all crossings in a period
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flux

theorem crossing_expansion (f g : ℝ → ℝ) {B P : ℝ}
    (hf : Differentiable ℝ f) (hp : Function.Periodic f (2*π))
    (hb : 0 < B) (hl : ∀ x y, |deriv f x - deriv f y| ≤ B * |x-y|)
    (hg : Continuous g) (gp : Function.Periodic g (2*π))
    (gc : ∀ x, |g x| ≤ P) (gl : ∀ x y, |g x - g y| ≤ P * |x-y|) :
    let s := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then |deriv f a| else 0
    let γ := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then max (-deriv f a) 0 else 0
    Summable s ∧ ∑' a, s a ≤ B * (2*π) ∧
      Summable (fun a => g a * γ a ^ 2) ∧
      ∀ r ∈ Ioc (0 : ℝ) (2*π),
        |(∫ x in (0 : ℝ)..2*π, g x * (max (f x) 0 * max (-f (x+r)) 0)) -
          ((∑' a, g a * γ a ^ 2)/6) * r^3| ≤
          P * B^2 * (4*(2*π)+(4+2*π)*(2*π)/6) * r^4 := by
  have h : Profile f B := ⟨hf,hp,hb,hl⟩
  have ht : Test g P := ⟨hg,gp,(abs_nonneg _).trans (gc 0),gc,gl⟩
  exact ⟨h.roots.1,h.roots.2,h.coefficients ht,fun _ hr => h.weighted_flux ht hr.1 hr.2⟩

end DeGregorio.Flux

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

/-!
# Integrating a differential inequality on a closed interval

Allow a boundary flux to have large derivatives. We require integrability of
the lower bound only. This form works also at a degenerate endpoint.
-/

@[expose] public section
open Set MeasureTheory

namespace DeGregorio

theorem integral_le_boundary {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt g d x ∧ f x ≤ d) :
    (∫ x in a..b, f x) ≤ g b - g a := by
  have hh : ∀ x ∈ Icc a b, HasDerivAt g (deriv g x) x ∧ f x ≤ deriv g x := by
    intro x hx
    obtain ⟨d, hd, he⟩ := h x hx
    rw [hd.deriv]
    exact ⟨hd, he⟩
  exact intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
    (fun x hx => (hh x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hh x (Ioo_subset_Icc_self hx)).1.hasDerivWithinAt)
    (hf.integrableOn_Icc) (fun x hx => (hh x (Ioo_subset_Icc_self hx)).2)

theorem continuous_of_derivatives {f f' : ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) : ContinuousOn f s :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt

end DeGregorio

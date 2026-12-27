module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The Fisher finite part on the lift -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Classical

namespace DeGregorio.Fisher

/-- Section 6, the repeated middle node. -/
theorem divided_difference {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {l x r : ℝ}
    (hx : x ∈ Ioo l r) (hl : f l = 0) (he : f x = 0) (hr : f r = 0) :
    ∃ t ∈ Ioo l r, deriv f x = deriv (deriv (deriv f)) t * (x-l)*(x-r)/6 := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 6, the two sums over zeros. -/
theorem slope_sums {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {a b : ℝ} (hab : a ≤ b) :
    let Z := {x : ℝ // x ∈ Icc a b ∧ f x = 0}
    Summable (fun x : Z => √|deriv f x.val|) ∧
    Summable (fun x : Z => |deriv f x.val| * (1 + |log (|deriv f x.val|)|)) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 6, the arc finite part. -/
theorem two_poles {f : ℝ → ℝ} {B l r : ℝ} (hd : Differentiable ℝ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hv : ∀ x y, |deriv f x-deriv f y| ≤ B*|x-y|)
    (hlr : l < r) (hl : f l = 0) (hr : f r = 0)
    (hi : ∀ x ∈ Ioo l r, f x ≠ 0) :
    let E := fun x => (deriv f x)^2 / |f x| - |deriv f l|/(x-l) - |deriv f r|/(r-x)
    (∀ x ∈ Ioo l r, |E x| ≤ 4*B) ∧ IntervalIntegrable E volume l r ∧
    ∀ (x y : ℝ → ℝ), Tendsto x (𝓝[>] 0) (𝓝 l) → Tendsto y (𝓝[>] 0) (𝓝 r) →
      (∀ᶠ t in 𝓝[>] 0, x t ∈ Ioo l r ∧ y t ∈ Ioo l r) →
      Tendsto (fun t => (∫ v in x t..y t, (deriv f v)^2 / |f v|) +
        |deriv f l| * log (x t-l) + |deriv f r| * log (r-y t)) (𝓝[>] 0)
        (𝓝 ((∫ v in l..r, E v) + (|deriv f l|+|deriv f r|)*log (r-l))) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 6.1, absolute convergence of the Fisher information. -/
theorem family_finite {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (c : ℝ) :
    let A := {z : ℝ × ℝ // z.1 < z.2 ∧ f z.1 = 0 ∧ f z.2 = 0 ∧
      (∀ x ∈ Ioo z.1 z.2, f x ≠ 0) ∧ z.1 ∈ Ico c (c+2*π)}
    Countable A ∧ ∃ F : A → ℝ, Summable (fun z => |F z|) ∧
      ∀ z : A, Tendsto (fun η =>
        (∫ x in (z.val.1+η)..(z.val.2-η), (deriv f x)^2 / |f x|) -
        (|deriv f z.val.1| + |deriv f z.val.2|) * log (1/η)) (𝓝[>] 0) (𝓝 (F z)) := by sorry

end DeGregorio.Fisher

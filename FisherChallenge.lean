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

namespace DeGregorio

structure SignArc (f : ℝ → ℝ) (a b : ℝ) : Prop where
  length : a < b
  left : f a = 0
  right : f b = 0
  interior : ∀ y ∈ Ioo a b, f y ≠ 0

namespace Fisher

abbrev Arcs (f : ℝ → ℝ) (c : ℝ) :=
  {z : ℝ × ℝ // SignArc f z.1 z.2 ∧ z.1 ∈ Ico c (c+2*π)}

def density (f : ℝ → ℝ) (x : ℝ) := (deriv f x)^2 / |f x|

def remainder (f : ℝ → ℝ) (l r x : ℝ) :=
  density f x - |deriv f l|/(x-l) - |deriv f r|/(r-x)

def part (f : ℝ → ℝ) (l r : ℝ) :=
  (∫ t in l..r, remainder f l r t) + (|deriv f l|+|deriv f r|)*log (r-l)

def information (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, part f z.val.1 z.val.2

def entropy (s : ℝ) := s * (1 + |log s|)

def chargeSum (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, (entropy |deriv f z.val.1| + entropy |deriv f z.val.2|)

def mass (f : ℝ → ℝ) := 1 + ∫ x in (0:ℝ)..2*π, |f x|

def variation (f : ℝ → ℝ) (l r : ℝ) := ∫ x in l..r, |deriv f x|

def energy (f : ℝ → ℝ) (l r : ℝ) := ∫ x in l..r, (deriv f x)^2

def norm3 (f : ℝ → ℝ) :=
  √((∫ x in (0:ℝ)..2*π, (f x)^2) + energy (deriv (deriv f)) 0 (2*π))

def coefficient (f : ℝ → ℝ) (c S : ℝ) := 1 + 25*chargeSum f c + 4*S

def level (f : ℝ → ℝ) (c K₀ K₁ : ℝ) :=
  1 + mass f + information f c + K₁*log (K₀ + norm3 f)

end Fisher
end DeGregorio

namespace DeGregorio.Fisher

/-- Lemma 6.1, norms and growth from any root. -/
theorem fisher_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) :
    let Y := level f c K₀ K₁
    let W := sSup ((fun x => |f x|) '' Icc 0 (2*π))
    mass f + log (K₀+norm3 f) ≤ Y ∧
    W ≤ variation f 0 (2*π) ∧
    variation f 0 (2*π) ≤ √(mass f * Y) + 4*π*S ∧
    energy f 0 (2*π) ≤ W * Y + 8*π*S^2 ∧
    ∀ z, f z = 0 → (∀ x, |f x| ≤ |x-z| * Y) ∧
      ∀ l r, z ∈ Icc l r → r-l ≤ 2*π → energy f l r ≤ (r-l)*Y^2 := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 6.1, global strain bound and logarithmic modulus at zeros. -/
theorem strain_budget {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁)
    (hq : Continuous q) (hpq : Function.Periodic q (2*π)) (hh : ∀ k : ℤ,
      AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k)
    {R : ℝ} (hr : level f c K₀ K₁ ≤ R) :
    let W := sSup ((fun x => |f x|) '' Icc 0 (2*π))
    (∀ x, |q x| ≤ 36*(1+W)*(1+log R)) ∧
    ∀ z, f z = 0 → |q z| ≤ 48*R ∧
      ∀ x, 0 < |x-z| → |x-z| ≤ 1/4 →
        |q x-q z| ≤ 256*R*|x-z| * (1+|log (|x-z|)|) := by sorry

end DeGregorio.Fisher

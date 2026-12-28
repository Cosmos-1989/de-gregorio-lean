module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The full moment and localization estimates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical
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

namespace DeGregorio.Crossing

/-- Section 8, short pairs with a bounded endpoint. -/
theorem clipped_estimate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : Fisher.coefficient f c S ≤ K₁)
    {W : ℝ} (hw : 1 ≤ W) :
    let Y := Fisher.level f c K₀ K₁
    let H := fun a b : ℝ => min (max (-a*b) 0) (|a| * W)
    let E := fun r => (∫ x in (0:ℝ)..2*π, H (f x) (f (x+r)) + H (f (x+r)) (f x))/r^3
    IntegrableOn E (Ioc 0 π) ∧ (∫ r in Ioc 0 π, E r) ≤ 64*K₁*Y*W*(1+log Y) := by sorry

end DeGregorio.Crossing

namespace DeGregorio.Crossing

/-- Section 8, the signed source and the full centered forms. -/
theorem full_source {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : Fisher.coefficient f c S ≤ K₁)
    (Z A : Finset ℝ) (a W : ℝ) (hw : 1 ≤ W)
    (hz : ∀ z ∈ Z, f z = 0) (ha : ∀ z ∈ A, f z = 0)
    (h₁ : ∀ x ∈ Ioo a (a+2*π), ∀ y ∈ Ioc x (x+π), f x < -W → W < f y →
      ∃ i ∈ Z, i ∈ Ioo x y)
    (h₂ : ∀ i ∈ Z, ∀ x y, i ∈ Ioo x y → y-x ≤ π → 0 < f x * f y →
      W < |f x| → W < |f y| → ∃ j ∈ A, j ∈ Ioo x y) :
    let Y := Fisher.level f c K₀ K₁
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let p := fun x => max (f x) 0
    let n := fun x => max (-f x) 0
    let I := fun z => ∫ v : ℝ × ℝ, -f (z-v.2)*f (z+v.1)/(v.1+v.2)^3 ∂μ
    let D := fun z => ∫ v : ℝ × ℝ, max (f (z-v.2)*f (z+v.1)) 0/(v.1+v.2)^3 ∂μ
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), (n x*p (x+r)-p x*n (x+r))/r^3) ≤
      (∑ z ∈ Z, I z) + (1+(Z.card:ℝ)) *
        (64*K₁*Y*W*(1+log Y) + 2*Fisher.mass f^2 + ∑ z ∈ A, D z) := by sorry

end DeGregorio.Crossing

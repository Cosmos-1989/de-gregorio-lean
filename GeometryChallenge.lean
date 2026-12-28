module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Disjoint assignment and same-sign separation -/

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

def incident (f : ℝ → ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | SignArc f z.1 z.2 ∧ (z.1 ∈ S ∨ z.2 ∈ S)}

namespace Gaps

def successor (R : Set ℝ) (x : ℝ) := sInf (R ∩ Ioi x)

end Gaps

def rightEnds (f : ℝ → ℝ) (E : Set ℝ) := {b | ∃ a, (a,b) ∈ incident f E}
def arcLeft (f : ℝ → ℝ) (b : ℝ) := sSup {a | SignArc f a b}
def arcSign (f : ℝ → ℝ) (b : ℝ) := Real.sign (f ((arcLeft f b + b) / 2))

def orientation (f : ℝ → ℝ) (E : Set ℝ) (z : ℝ) :=
  (arcSign f (Gaps.successor (rightEnds f E) z) - arcSign f z) / 2

def retained (f : ℝ → ℝ) (E : Set ℝ) :=
  {z | z ∈ rightEnds f E ∧ orientation f E z ≠ 0}

namespace Crossing

def principal (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) :=
  ∃ a b, (a,b) ∈ incident f E ∧ x ∈ Ioo a b

end Crossing
end DeGregorio

namespace DeGregorio.Local

/-- Section 9, assignment to the upward transitions. -/
theorem unique_assignment (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E) (hn : (retained f E).Nonempty) :
    ∃ a ∈ retained f E, orientation f E a = -1 ∧
    ∃ Z : Finset ℝ, ∃ L R : ↥Z → ℝ,
      (∀ x, x ∈ Z ↔ x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1) ∧
      (∀ i : ↥Z, L i ∈ retained f E ∧ R i ∈ retained f E ∧
        a ≤ L i ∧ L i < (i:ℝ) ∧ (i:ℝ) < R i ∧ R i ≤ a+2*π) ∧
      (∀ i j : ↥Z, (i:ℝ) < j → R i ≤ L j) ∧
      ∀ l r, (l,r) ∈ incident f E → l ∈ Ico a (a+2*π) →
        ∃! i : ↥Z, (L i ≤ l ∧ r ≤ (i:ℝ) ∧ ∀ t ∈ Ioo l r, f t < 0) ∨
          ((i:ℝ) ≤ l ∧ r ≤ R i ∧ ∀ t ∈ Ioo l r, 0 < f t) := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Sections 9 and 10, off-diagonal inverse cube bound. -/
theorem parallel_rays (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E) (hz : ∀ z ∈ E, f z = 0)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (x y : ℝ) (hx : x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1)
    (hy : y ∈ retained f E ∧ y ∈ Icc a (a+2*π) ∧ orientation f E y = 1)
    (hne : x ≠ y) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (A : Finset ℝ) (hA : ∀ z, z ∈ A ↔ z ∈ E ∧ z ∈ Icc (a-8*π) (a+2*π+8*π)) :
    let g := fun s => if Crossing.principal f E s then f s else 0
    let l := fun z => if ε = 1 then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun z r => if 0 < r ∧ r < l z then ε*g (z+ε*r) else 0
    let d := min |x-y| (2*π-|x-y|)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let K := fun p : ℝ × ℝ => v x p.1 * v y p.2 / (p.1+p.2+d)^3
    Integrable K μ ∧ (∫ p, K p ∂μ) ≤ 2 * ∑ z ∈ A,
      ∫ p : ℝ × ℝ, max (f (z-p.2)*f (z+p.1)) 0 / (p.1+p.2)^3 ∂μ := by sorry

end DeGregorio.Local

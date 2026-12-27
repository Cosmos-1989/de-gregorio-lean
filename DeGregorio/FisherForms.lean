module
public import DeGregorio.Omitted

/-! # The Fisher density, its endpoint subtraction and the level -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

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

end DeGregorio.Fisher

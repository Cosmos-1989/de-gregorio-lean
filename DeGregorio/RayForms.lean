module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonnegative quadratic forms in logarithmic coordinates

The dissipation may take the value infinity until its finiteness
has been proved. A zero outer weight contributes zero even then.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

def k (h : ℝ) := cosh (h/2) / (4 * sinh (h/2)^2)

def D (F : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ∫⁻ v : ℝ, ENNReal.ofReal ((F t - F v)^2 * k (t-v))

def profile (α : ℝ) (n : ℝ → ℝ) (t : ℝ) :=
  (∫ b in (0 : ℝ)..exp t, n b) / (exp t)^α

def incoming (v : ℝ → ℝ) (y : ℝ) :=
  profile (5/2) (fun b => max (v (y-b)) 0)

def outgoing (v : ℝ → ℝ) (x : ℝ) :=
  profile (5/2) (fun b => max (-v (x+b)) 0)

def dissipation (v : ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ y in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (-v y) 0) * D (incoming v y)) +
  (∫⁻ x in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (v x) 0) * D (outgoing v x))

end DeGregorio.Ray

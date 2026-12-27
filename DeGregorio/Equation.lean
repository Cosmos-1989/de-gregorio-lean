module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# The periodic equation and the target of the formalization

Work with real lifts throughout. The multiplier relation is imposed on
every integer Fourier coefficient, including the mode zero. The velocity
has integral zero. Neither the mean of the datum nor its zero set is
restricted. The final definition is a proposition, with no proof assumed.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Real Set MeasureTheory
namespace DeGregorio

abbrev Field := ℝ → ℝ → ℝ

def coeff (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  AddCircle.fourierCoeffOn (show (0 : ℝ) < 2 * π from two_pi_pos)
    (fun x => (f x : ℂ)) n

def hilbertSymbol (n : ℤ) : ℂ :=
  if 0 < n then -Complex.I else if n < 0 then Complex.I else 0

def Hilbert (f g : ℝ → ℝ) : Prop :=
  ∀ n : ℤ, coeff g n = hilbertSymbol n * coeff f n

def Smooth (f : Field) := ContDiff ℝ ∞ (Function.uncurry f)
def Periodic (f : Field) := ∀ t, Function.Periodic (f t) (2 * π)
def dx (f : Field) : Field := fun t => deriv (f t)
def dt (f : Field) : Field := fun t x => deriv (fun s => f s x) t

/-- The material derivative of a field f along the velocity u. -/
def material (u f : Field) : Field := fun t x => dt f t x + u t x * dx f t x

def SmoothDatum (f : ℝ → ℝ) := ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * π)

structure Solution (w₀ : ℝ → ℝ) (w u : Field) : Prop where
  vorticity : Smooth w
  velocity : Smooth u
  w_periodic : Periodic w
  u_periodic : Periodic u
  initial : w 0 = w₀
  normalized : ∀ t, (∫ x in (0 : ℝ)..(2 * π), u t x) = 0
  strain : ∀ t, Hilbert (w t) (dx u t)
  equation : ∀ t x, material u w t x = dx u t x * w t x

/-- Full integer Sobolev norm on a period, with Lebesgue measure. -/
def sobolev3 (f : ℝ → ℝ) : ℝ :=
  √(∑ j ∈ Finset.range 4, ∫ x in (0 : ℝ)..(2 * π), iteratedDeriv j f x ^ 2)

def supNorm (f : ℝ → ℝ) : ℝ :=
  sSup ((fun x => |f x|) '' Icc 0 (2 * π))

/-- Integrability is included explicitly as the real-valued integral
alone cannot distinguish a finite integral from a divergent one. -/
def StripBound (w u : Field) (T : ℝ) : Prop :=
  IntervalIntegrable (fun s => supNorm (dx u s)) volume (-T) T ∧
  ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
    sobolev3 (w s) + (∫ t in -T..T, supNorm (dx u t)) ≤ C

/-- Theorem 1.1 of the paper. This is the outstanding target. The uniqueness
quantifier ranges over all solutions, independently of their strip bounds. -/
def GlobalRegularity : Prop :=
  ∀ w₀ : ℝ → ℝ, SmoothDatum w₀ →
    ∃ w u : Field, Solution w₀ w u ∧
      (∀ w' u' : Field, Solution w₀ w' u' → w' = w ∧ u' = u) ∧
      ∀ T : ℝ, 0 < T → StripBound w u T

end DeGregorio

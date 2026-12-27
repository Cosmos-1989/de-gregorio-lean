module
public import DeGregorio.FourierPairs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FunProp

/-!
# A real harmonic with arbitrary phase and offset

Compute its actual Fourier coefficients by uniqueness of a summable
Fourier series. This also supplies a normalization check for the sign
of the Hilbert multiplier in the equation.
-/

@[expose] public section
noncomputable section
open Real
open scoped ComplexConjugate ContDiff
namespace DeGregorio.Fourier

def harmonic (n : ℕ) (m A θ x : ℝ) := m + A * cos (n * x + θ)

theorem harmonic_periodic (n : ℕ) (m A θ : ℝ) :
    Function.Periodic (harmonic n m A θ) (2 * π) := by
  intro x
  rw [harmonic, harmonic, show (n : ℝ) * (x + 2 * π) + θ = n * x + θ + n * (2 * π)
    by ring, cos_add_nat_mul_two_pi]

theorem harmonic_smooth (n : ℕ) (m A θ : ℝ) : SmoothDatum (harmonic n m A θ) :=
  ⟨by unfold harmonic; fun_prop, harmonic_periodic n m A θ⟩

def phase (θ : ℝ) := Complex.exp (θ * Complex.I)

theorem phased (n : ℕ) (x θ : ℝ) :
    phase θ * basis n x + conj (phase θ) * basis (-n) x = 2 * (cos (n * x + θ) : ℂ) := by
  rw [basis_neg, ← map_mul, Complex.add_conj]
  have he : phase θ * basis n x = Complex.exp (((n * x + θ : ℝ) : ℂ) * Complex.I) := by
    rw [phase, basis_exp, ← Complex.exp_add, Int.cast_natCast]
    congr 1
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]
  push_cast
  rfl

theorem harmonic_coeff (n : ℕ) (m A θ : ℝ) (k : ℤ) :
    coeff (harmonic n m A θ) k =
      (if k = 0 then (m : ℂ) else 0) +
      (if k = n then (A : ℂ) / 2 * phase θ else 0) +
      (if k = -n then (A : ℂ) / 2 * conj (phase θ) else 0) := by
  refine congrFun (identify (harmonic_smooth n m A θ) (c := fun k =>
      (if k = 0 then (m : ℂ) else 0) +
      (if k = n then (A : ℂ) / 2 * phase θ else 0) +
      (if k = -n then (A : ℂ) / 2 * conj (phase θ) else 0)) ?_) k
  intro x
  have hs (j : ℤ) (a : ℂ) : HasSum (fun k => (if k = j then a else 0) * basis k x)
      (a * basis j x) :=
    (hasSum_ite_eq j (a * basis j x)).congr_fun (fun k => by
      by_cases h : k = j <;> simp [h])
  have he := ((hs 0 m).add (hs n (A / 2 * phase θ))).add (hs (-n) (A / 2 * conj (phase θ)))
  rw [basis_zero, mul_one] at he
  have hv : (harmonic n m A θ x : ℂ) = m + A / 2 * phase θ * basis n x +
      A / 2 * conj (phase θ) * basis (-n) x := by
    rw [harmonic]
    rw [Complex.ofReal_add, Complex.ofReal_mul]
    linear_combination -(A : ℂ) / 2 * phased n x θ
  rw [hv]
  exact he.congr_fun (fun k => by simp only [add_mul])

end DeGregorio.Fourier

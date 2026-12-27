module
public import DeGregorio.Fields
public import Mathlib.Analysis.PSeries

/-!
# Fourier coefficients of smooth periodic functions

These are Lebesgue integrals over a period. In particular there is no
assumption of convergence of a Fourier expansion in the PDE definition.
-/

@[expose] public section
noncomputable section
open scoped ContDiff ComplexConjugate
open Real Set MeasureTheory
namespace DeGregorio

theorem SmoothDatum.derivative {f : ℝ → ℝ} (h : SmoothDatum f) : SmoothDatum (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp h.1).2, periodic_deriv h.2⟩

theorem SmoothDatum.jet {f : ℝ → ℝ} (h : SmoothDatum f) (j : ℕ) :
    SmoothDatum (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.derivative

namespace Fourier

def basis (n : ℤ) (x : ℝ) : ℂ := AddCircle.fourier n (x : AddCircle (2 * π))

theorem basis_continuous (n : ℤ) : Continuous (basis n) :=
  (AddCircle.fourier n).continuous.comp (AddCircle.continuous_mk' _)

theorem basis_neg (n : ℤ) (x : ℝ) : basis (-n) x = conj (basis n x) :=
  AddCircle.fourier_neg

theorem basis_zero (x : ℝ) : basis 0 x = 1 := AddCircle.fourier_zero

theorem basis_add (n k : ℤ) (x : ℝ) : basis (n+k) x = basis n x * basis k x :=
  AddCircle.fourier_add

theorem basis_exp (n : ℤ) (x : ℝ) : basis n x = Complex.exp (((n : ℝ) * x : ℝ) * Complex.I) := by
  rw [basis, AddCircle.fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  field_simp

theorem basis_norm (n : ℤ) (x : ℝ) : ‖basis n x‖ = 1 := by
  rw [basis_exp, Complex.norm_exp_ofReal_mul_I]

theorem integral_formula (f : ℝ → ℝ) (n : ℤ) :
    coeff f n = (1 / (2 * π) : ℝ) • ∫ x in (0 : ℝ)..(2 * π), basis (-n) x * (f x : ℂ) := by
  rw [coeff, AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  rfl

theorem zero (f : ℝ → ℝ) :
    coeff f 0 = (((1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π), f x : ℝ) : ℂ) := by
  rw [integral_formula]
  simp only [neg_zero, basis_zero, one_mul, intervalIntegral.integral_ofReal, Complex.real_smul,
    Complex.ofReal_mul]

theorem conj_coeff (f : ℝ → ℝ) (n : ℤ) : coeff f (-n) = conj (coeff f n) := by
  rw [integral_formula, integral_formula, Complex.real_smul, Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  simp only [intervalIntegral, map_sub, ← integral_conj, map_mul, Complex.conj_ofReal,
    ← basis_neg]

theorem norm_bound (f : ℝ → ℝ) (n : ℤ) :
    ‖coeff f n‖ ≤ (1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π), |f x| := by
  rw [integral_formula, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le).trans ?_
  simp only [norm_mul, basis_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]

theorem derivative {f : ℝ → ℝ} (h : SmoothDatum f) (n : ℤ) :
    coeff (deriv f) n = Complex.I * n * coeff f n := by
  have hd := (contDiff_infty_iff_deriv.mp h.1).1
  have he : f (2 * π) = f 0 := by simpa using h.2 0
  by_cases hn : n = 0
  · subst n
    have hder := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hd x).hasDerivAt) (h.derivative.1.continuous.intervalIntegrable 0 (2 * π))
    simp [zero, hder, he]
  · have hc := AddCircle.fourierCoeffOn_of_hasDerivAt two_pi_pos hn
      (f := fun x => (f x : ℂ)) (f' := fun x => ((deriv f x : ℝ) : ℂ))
      (fun x _ => (hd x).hasDerivAt.ofReal_comp)
      (h.derivative.1.continuous.ofReal.intervalIntegrable _ _)
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hi := Complex.I_ne_zero
    unfold coeff
    rw [hc, he, sub_self, mul_zero, Complex.ofReal_zero, sub_zero]
    push_cast
    field_simp
    ring

theorem jet {f : ℝ → ℝ} (h : SmoothDatum f) (j : ℕ) (n : ℤ) :
    coeff (iteratedDeriv j f) n = (Complex.I * n) ^ j * coeff f n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, derivative (h.jet j), ih, pow_succ']
    ring

end Fourier
end DeGregorio

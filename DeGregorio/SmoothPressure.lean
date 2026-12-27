module
public import DeGregorio.FourierSeries
public import DeGregorio.PressureCurvature

/-!
# The pressure estimate for smooth periodic velocity and vorticity

The sole relation between the two functions is the Hilbert multiplier
condition. Fourier inversion identifies both differentiated fields. In
particular, weighted summability and differentiability of the infinite
pressure are conclusions of the argument.
-/

@[expose] public section
noncomputable section
open Real
open scoped ContDiff
namespace DeGregorio.Pressure

def realMode (u : ℝ → ℝ) (n : ℕ) := (coeff u n).re
def imagMode (u : ℝ → ℝ) (n : ℕ) := (coeff u n).im
def realPart (u : ℝ → ℝ) := phaseRe (realMode u) (imagMode u)
def imagPart (u : ℝ → ℝ) := phaseIm (realMode u) (imagMode u)
def P (u : ℝ → ℝ) := oddPressure (realPart u) (imagPart u)
def Λ (u w : ℝ → ℝ) (x : ℝ) :=
  deriv (deriv (P u)) x + (deriv (deriv u) x ^ 2 + deriv w x ^ 2) / 2

theorem phases {u : ℝ → ℝ} (hu : SmoothDatum u) :
    Rotation (realPart u) (imagPart u) (fun n => 2 * (|realMode u n| + |imagMode u n|)) :=
  rotate _ _ (Fourier.weighted hu)

theorem re_basis (u : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (coeff u n * Fourier.basis n x).re = realPart u n x := by
  rw [Fourier.basis_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Int.cast_natCast]
  rfl

theorem im_basis (u : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (coeff u n * Fourier.basis n x).im = imagPart u n x := by
  rw [Fourier.basis_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Int.cast_natCast]
  rfl

theorem strain_eq {u : ℝ → ℝ} (hu : SmoothDatum u) :
    strainField (imagPart u) = deriv u := by
  have hv : velocity (realPart u) = fun x => u x + (coeff u 0).re := by
    funext x
    have h := (Fourier.real_series hu x).tsum_eq
    simp_rw [re_basis, tsum_mul_left] at h
    exact h
  funext x
  have dh := (phases hu).du x
  rw [hv] at dh
  exact dh.unique (((contDiff_infty_iff_deriv.mp hu.1).1 x).hasDerivAt.add_const _)

theorem positive_mode {u w : ℝ → ℝ} (hu : SmoothDatum u)
    (hh : Hilbert w (deriv u)) {n : ℕ} (hn : n ≠ 0) :
    coeff w n = -(n : ℂ) * coeff u n := by
  have he := hh n
  rw [Fourier.derivative hu, hilbertSymbol, ite_eq_left (by omega : (0 : ℤ) < n),
    Int.cast_natCast] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination he

theorem vorticity_eq {u w : ℝ → ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hh : Hilbert w (deriv u)) :
    vorticity (coeff w 0).re (realPart u) = w := by
  funext x
  have he := ((hasSum_ite_eq (0 : ℕ) (2 * (coeff w 0).re)).sub
    (Fourier.real_series hw x)).tsum_eq
  have hterm (n : ℕ) :
      (if n = 0 then 2 * (coeff w 0).re else 0) - 2 * (coeff w n * Fourier.basis n x).re =
        2 * ((n : ℝ) * realPart u n x) := by
    by_cases hn : n = 0
    · simp [hn, Fourier.basis_zero]
    · rw [ite_eq_right hn, positive_mode hu hh hn, mul_assoc, ← re_basis,
        neg_mul, Complex.neg_re, Complex.mul_re]
      simp
  simp_rw [hterm] at he
  rw [tsum_mul_left] at he
  unfold vorticity
  linarith only [he]

theorem pointwise {u w : ℝ → ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hh : Hilbert w (deriv u)) (x : ℝ) :
    0 ≤ P u x ∧ deriv u x ^ 2 / 3 ≤ Λ u w x ∧
      deriv (P u) x ^ 2 ≤ 2 / 3 * P u x * Λ u w x := by
  have hr := phases hu
  have he := hr.curvature (coeff w 0).re x
  dsimp only at he
  rw [← hr.tails, strain_eq hu, vorticity_eq hu hw hh] at he
  exact he

/-- Lemma 2.1 for smooth functions, with all Fourier and tail sums
specified by standard Mathlib definitions. No bound on the mean is needed. -/
theorem smooth_curvature (u w : ℝ → ℝ) (x : ℝ)
    (cu : ContDiff ℝ ∞ u) (pu : Function.Periodic u (2 * π))
    (cw : ContDiff ℝ ∞ w) (pw : Function.Periodic w (2 * π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv u y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w y : ℂ)) n) :
    let U := fun n : ℕ => AddCircle.fourierCoeffOn two_pi_pos (fun y => (u y : ℂ)) n
    let a := fun (n : ℕ) (y : ℝ) => (U n).re * cos (n * y) - (U n).im * sin (n * y)
    let b := fun (n : ℕ) (y : ℝ) => (U n).re * sin (n * y) + (U n).im * cos (n * y)
    let p := fun (y : ℝ) (k : ℕ) => 2 * (2 * (k : ℝ) + 1) *
      ((∑' n : ℕ, if k < n then a n y else 0) ^ 2 +
       (∑' n : ℕ, if k < n then b n y else 0) ^ 2)
    let P := fun y => ∑' k, p y k
    let L := deriv (deriv P) x + (deriv (deriv u) x ^ 2 + deriv w x ^ 2) / 2
    Summable (p x) ∧ DifferentiableAt ℝ P x ∧ DifferentiableAt ℝ (deriv P) x ∧
      0 ≤ P x ∧ deriv u x ^ 2 / 3 ≤ L ∧ deriv P x ^ 2 ≤ 2 / 3 * P x * L := by
  have hu : SmoothDatum u := ⟨cu,pu⟩
  have hc := pressure_curvature (realMode u) (imagMode u) (coeff w 0).re x (Fourier.weighted hu)
  exact ⟨hc.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, pointwise hu ⟨cw,pw⟩ hh x⟩

end DeGregorio.Pressure

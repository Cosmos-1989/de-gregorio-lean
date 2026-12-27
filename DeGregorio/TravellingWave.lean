module
public import DeGregorio.Harmonics
public import DeGregorio.Uniqueness

/-!
# A global family with nonzero mean

On one frequency the nonlinear stretching and transport cancel up to
the action of the mean. The exact time dependence checks both the sign of
the Hilbert transform and the normalization of the velocity.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace DeGregorio
namespace Fourier

theorem harmonic_hilbert {n : ℕ} (hn : 0 < n) (m A θ : ℝ) :
    Hilbert (harmonic n m A θ) (deriv (harmonic n 0 (-A / n) θ)) := by
  intro k
  rw [derivative (harmonic_smooth ..), harmonic_coeff, harmonic_coeff]
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases eq_or_ne k 0 with h|h
  · simp [h, symbol_zero]
  rcases eq_or_ne k (n : ℤ) with hp|hp
  · subst k
    rw [symbol_pos (by omega)]
    simp only [h, ite_false, ite_true, show (n : ℤ) ≠ -n by omega, Int.cast_natCast,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast, zero_add, add_zero]
    field_simp
  rcases eq_or_ne k (-(n : ℤ)) with hm|hm
  · subst k
    rw [symbol_neg (by omega)]
    simp only [h, hp, ite_false, ite_true, Int.cast_neg, Int.cast_natCast, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_natCast, zero_add]
    field_simp
  simp [h, hp, hm]

theorem harmonic_mean_zero {n : ℕ} (hn : 0 < n) (A θ : ℝ) :
    (∫ x in (0 : ℝ)..(2 * π), harmonic n 0 A θ x) = 0 := by
  have h := harmonic_coeff n 0 A θ 0
  rw [zero] at h
  have hz : (0 : ℤ) ≠ n := by omega
  have hz' : (0 : ℤ) ≠ -n := by omega
  simp only [hz, hz', ite_false, ite_true, Complex.ofReal_zero, add_zero,
    Complex.ofReal_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem harmonic_x (n : ℕ) (m A θ x : ℝ) :
    deriv (harmonic n m A θ) x = -A * n * sin (n * x + θ) := by
  have h := (((hasDerivAt_id' x).const_mul (n : ℝ)).add_const θ).cos
  exact (((h.const_mul A).const_add m).deriv.trans (by ring))

theorem harmonic_t (n : ℕ) (m A θ t x : ℝ) :
    deriv (fun s => harmonic n m A (θ - m * s) x) t =
      m * A * sin (n * x + (θ - m * t)) := by
  have h := ((((hasDerivAt_id' t).const_mul m).const_sub θ).const_add ((n : ℝ) * x)).cos
  exact (((h.const_mul A).const_add m).deriv.trans (by ring))

theorem harmonic_solution {n : ℕ} (hn : 0 < n) (m A θ : ℝ) :
    Solution (harmonic n m A θ)
      (fun t => harmonic n m A (θ - m * t))
      (fun t => harmonic n 0 (-A / n) (θ - m * t)) := by
  constructor
  · unfold Smooth Function.uncurry harmonic
    fun_prop
  · unfold Smooth Function.uncurry harmonic
    fun_prop
  · exact fun _ => harmonic_periodic _ _ _ _
  · exact fun _ => harmonic_periodic _ _ _ _
  · simp
  · exact fun _ => harmonic_mean_zero hn _ _
  · exact fun _ => harmonic_hilbert hn _ _ _
  · intro t x
    change deriv (fun s => harmonic n m A (θ - m * s) x) t +
      harmonic n 0 (-A / n) (θ - m * t) x * deriv (harmonic n m A (θ - m * t)) x =
      deriv (harmonic n 0 (-A / n) (θ - m * t)) x * harmonic n m A (θ - m * t) x
    rw [harmonic_t, harmonic_x, harmonic_x]
    simp only [harmonic, zero_add]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp

end Fourier

/-- Every real offset, amplitude and phase gives a smooth global solution
with this initial profile, including constant data when A = 0. -/
theorem travelling_wave {n : ℕ} (hn : 0 < n) (m A θ : ℝ) :
    let w := fun t x : ℝ => m + A * cos (n * x + (θ - m * t))
    let u := fun t x : ℝ => (-A / n) * cos (n * x + (θ - m * t))
    ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
    (∀ t, Function.Periodic (w t) (2 * π)) ∧ (∀ t, Function.Periodic (u t) (2 * π)) ∧
    (∀ x, w 0 x = m + A * cos (n * x + θ)) ∧
    ∀ t, (∫ x in (0 : ℝ)..(2 * π), u t x) = 0 ∧
      (∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun y => ((deriv (u t) y : ℝ) : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (w t y : ℂ)) k) ∧
      ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x = deriv (u t) x * w t x := by
  have hs := Fourier.harmonic_solution hn m A θ
  have hv : (fun t => Fourier.harmonic n 0 (-A / n) (θ - m * t)) =
      fun t x : ℝ => (-A / n) * cos (n * x + (θ - m * t)) := by
    funext t x
    rw [Fourier.harmonic, zero_add]
  rw [hv] at hs
  exact ⟨hs.vorticity, hs.velocity, hs.w_periodic, hs.u_periodic, congrFun hs.initial,
    fun t => ⟨hs.normalized t, hs.strain t, hs.equation t⟩⟩

end DeGregorio

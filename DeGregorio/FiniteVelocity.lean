module
public import DeGregorio.FiniteModes

/-! # Velocity and vorticity of a finite-dimensional state -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier

open scoped ContDiff ComplexConjugate

variable {N : ℕ}

def factor (n : ℤ) : ℂ := if 0 < n then -(n:ℂ)⁻¹ else (n:ℂ)⁻¹

theorem factor_neg (n : ℤ) : factor (-n) = conj (factor n) := by
  rcases lt_trichotomy n 0 with h|h|h
  · simp [factor,h.not_gt,h]
  · subst n; simp [factor]
  · simp [factor,h,h.not_gt]

theorem factor_symbol (n : ℤ) : Complex.I * (n:ℂ) * factor n = hilbertSymbol n := by
  rcases lt_trichotomy n 0 with h|h|h
  · simp [factor,hilbertSymbol,h,h.not_gt, h.ne]
  · subst n; simp [factor,hilbertSymbol]
  · simp [factor,hilbertSymbol,h,h.ne']

def inverse (a : Modes N) : Modes N := fun n => factor n * a n

def velocity (a : Modes N) := polynomial (inverse a)

theorem inverse_smooth (N : ℕ) : ContDiff ℝ ∞ (inverse (N:=N)) :=
  contDiff_pi.mpr fun i => contDiff_const.mul (contDiff_apply ℝ (fun _ => ℂ) i)

theorem velocity_spectrum (a : Modes N) (n : ℤ) :
    coeff (velocity a) n = factor n * symm a n := by
  have hr (j : ℤ) : read (inverse a) j = factor j * read a j := by
    unfold read inverse
    split <;> simp
  rw [velocity,spectrum,symm,symm,hr,hr,factor_neg,map_mul,starRingEnd_self_apply]
  ring

theorem velocity_zero (a : Modes N) : coeff (velocity a) 0 = 0 := by
  simp [velocity_spectrum,factor]

theorem normalized (a : Modes N) : (∫ x in (0:ℝ)..2*π, velocity a x) = 0 := by
  have h := velocity_zero a
  rw [Fourier.zero, Complex.ofReal_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem relation (a : Modes N) : Hilbert (polynomial a) (deriv (velocity a)) := by
  intro n
  rw [derivative (show SmoothDatum (velocity a) from data (inverse a)),velocity_spectrum,spectrum,← mul_assoc,factor_symbol]

theorem curve {a : ℝ → Modes N} (h : ContDiff ℝ ∞ a) : Smooth (fun t => polynomial (a t)) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (a p.1,p.2)) :=
    (h.comp contDiff_fst).prodMk contDiff_snd
  unfold Smooth
  change ContDiff ℝ ∞ ((fun b : Modes N × ℝ => polynomial b.1 b.2) ∘
    fun p : ℝ × ℝ => (a p.1,p.2))
  exact (smooth_polynomial (N:=N)).comp hs

theorem velocity_curve {a : ℝ → Modes N} (h : ContDiff ℝ ∞ a) :
    Smooth (fun t => velocity (a t)) := curve ((inverse_smooth N).comp h)

end DeGregorio.Galerkin

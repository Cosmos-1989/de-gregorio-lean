module
public import DeGregorio.FourierPairs

/-!
# Spectral estimates for differences of smooth solutions

Parseval gives both the L² contraction of the Hilbert transform and the
unit Poincaré constant for the normalized velocity. No mean restriction
is placed on the vorticity.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio

theorem SmoothDatum.sub {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g) :
    SmoothDatum (fun x => f x - g x) := ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem Smooth.minus {f g : Field} (hf : Smooth f) (hg : Smooth g) :
    Smooth (fun t x => f t x - g t x) := ContDiff.sub hf hg

theorem Fourier.coeff_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    coeff (fun x => f x - g x) n = coeff f n - coeff g n := by
  simp_rw [integral_formula, Complex.ofReal_sub, mul_sub]
  rw [intervalIntegral.integral_sub (f := fun x => basis (-n) x * (f x : ℂ)) (g := fun x => basis (-n) x * (g x : ℂ))
    (((basis_continuous (-n)).mul hf.ofReal).intervalIntegrable _ _)
    (((basis_continuous (-n)).mul hg.ofReal).intervalIntegrable _ _), smul_sub]

theorem Hilbert.sub {w q v r : ℝ → ℝ} (h : Hilbert w q) (h' : Hilbert v r)
    (hw : Continuous w) (hq : Continuous q) (hv : Continuous v) (hr : Continuous r) :
    Hilbert (fun x => w x - v x) (fun x => q x - r x) := by
  intro n
  rw [Fourier.coeff_sub hq hr, Fourier.coeff_sub hw hv, h n, h' n, mul_sub]

namespace Energy

def mass (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * π), f x ^ 2

theorem nonneg (f : ℝ → ℝ) : 0 ≤ mass f :=
  intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => sq_nonneg _)

theorem parseval {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun k => ‖coeff f k‖ ^ 2) ((2 * π)⁻¹ * mass f) := by
  have hm : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioc 0 (2 * π))) := by
    apply (memLp_two_iff_integrable_sq_norm hf.ofReal.aestronglyMeasurable).mpr
    exact (hf.ofReal.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simpa only [coeff, mass, sub_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    smul_eq_mul] using AddCircle.hasSum_sq_fourierCoeffOn two_pi_pos hm

theorem compare {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n, ‖coeff f n‖ ≤ ‖coeff g n‖) : mass f ≤ mass g :=
  le_of_mul_le_mul_left (hasSum_le (fun n => pow_le_pow_left₀ (norm_nonneg _) (h n) 2)
    (parseval hf) (parseval hg)) (inv_pos.mpr two_pi_pos)

theorem hilbert {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : Hilbert f g) : mass g ≤ mass f := by
  refine compare hg hf (fun n => ?_)
  rw [h n, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (Fourier.hsymbol_norm n)

theorem poincare {f : ℝ → ℝ} (hf : SmoothDatum f)
    (hm : (∫ x in (0 : ℝ)..(2 * π), f x) = 0) :
    mass f ≤ mass (deriv f) := by
  refine compare hf.1.continuous hf.derivative.1.continuous (fun n => ?_)
  by_cases hn : n = 0
  · subst n
    rw [Fourier.zero, hm, mul_zero, Complex.ofReal_zero, norm_zero]
    exact norm_nonneg _
  · rw [Fourier.derivative hf, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast Int.one_le_abs hn)

theorem mass_zero {f : ℝ → ℝ} (hf : SmoothDatum f) (h : mass f = 0) : ∀ x, f x = 0 := by
  have hs := parseval hf.1.continuous
  rw [h, mul_zero] at hs
  have hz (n : ℤ) : coeff f n = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (le_hasSum hs n (fun _ _ => sq_nonneg _)) (sq_nonneg _)))
  intro x
  have he := (Fourier.inversion hf x).tsum_eq.symm
  simpa [hz] using he

end Energy
end DeGregorio

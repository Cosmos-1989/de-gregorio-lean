module
public import DeGregorio.FourierShift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unit frequency cells for the pressure trace

The frequency is angular. Averages of one cell are bounded by
one, and oscillation gives a second bound on every cell except
the first.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Trace

def wave (z t : ℝ) := Complex.exp (((z*t:ℝ):ℂ)*Complex.I)
def cell (k : ℕ) (t : ℝ) := ∫ z in (k:ℝ)..(k:ℝ)+1, wave z t

theorem wave_norm (z t : ℝ) : ‖wave z t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_cont : Continuous (Function.uncurry wave) := by
  unfold Function.uncurry wave
  fun_prop

theorem wave_deriv (z t : ℝ) :
    HasDerivAt (wave z) (wave z t * ((z:ℂ)*Complex.I)) t := by
  have h := ((((hasDerivAt_id' t).const_mul z).ofReal_comp).mul_const Complex.I).cexp
  simpa only [mul_one,wave] using! h

theorem cell_cont (k : ℕ) : Continuous (cell k) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry wave
  fun_prop

theorem cell_norm (k : ℕ) (t : ℝ) : ‖cell k t‖ ≤ 1 := by
  simpa [cell] using (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun z => wave z t) (a := (k:ℝ)) (b := (k:ℝ)+1) (fun z _ => (wave_norm z t).le))

theorem cell_sum (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range n, cell k t = (n:ℂ) * ∫ x in (0:ℝ)..1, Fourier.basis n (t*x) := by
  have hi : Continuous (fun z => wave z t) := wave_cont.comp (continuous_id.prodMk continuous_const)
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)) (n := n) (μ := volume) (fun k _ => hi.intervalIntegrable _ _)
  have hj := intervalIntegral.smul_integral_comp_mul_left
    (a := (0:ℝ)) (b := 1) (fun z => wave z t) n
  have hu (x : ℝ) : Fourier.basis n (t*x) = wave (n*x) t := by
    rw [Fourier.basis_exp,Int.cast_natCast,wave,show (n:ℝ)*(t*x)=n*x*t by ring]
  simp only [Nat.cast_zero,Nat.cast_succ] at he
  simp only [mul_zero,mul_one,Complex.real_smul,Complex.ofReal_natCast] at hj
  simp only [cell,he,hu,hj]

theorem wave_integral (a b : ℝ) {z : ℝ} (hz : 0 < z) :
    ‖∫ t in a..b, wave z t‖ ≤ 2/z := by
  have hc : Continuous (wave z) := wave_cont.comp (continuous_const.prodMk continuous_id)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => wave_deriv z t)
    ((hc.mul (continuous_const (y := (z:ℂ)*Complex.I))).intervalIntegrable (μ := volume) a b)
  rw [intervalIntegral.integral_mul_const] at he
  have hb := norm_sub_le (wave z b) (wave z a)
  rw [← he,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_eq_abs,
    abs_of_pos hz,wave_norm,wave_norm] at hb
  rw [le_div_iff₀ hz]
  simpa only [one_add_one_eq_two] using hb

theorem cell_integral (a b : ℝ) {k : ℕ} (hk : 0 < k) :
    ‖∫ t in a..b, cell k t‖ ≤ 2/k := by
  have hc : Continuous (Function.uncurry fun t z => wave z t) := wave_cont.comp continuous_swap
  unfold cell
  rw [intervalIntegral_intervalIntegral_swap (h :=
    (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2/(k:ℝ)) ?_).trans_eq
    (by simp)
  intro z hz
  rw [uIoc_of_le (by linarith : (k:ℝ) ≤ (k:ℝ)+1)] at hz
  exact (wave_integral a b (hp.trans hz.1)).trans
    (div_le_div_of_nonneg_left (by norm_num) hp hz.1.le)

end DeGregorio.Trace

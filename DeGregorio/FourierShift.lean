module
public import DeGregorio.Energy

/-! # Translation, scalar multiplication and uniqueness for continuous data -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fourier

theorem basis_periodic (n : ℤ) : Function.Periodic (basis n) (2*π) := by
  intro x
  rw [basis,basis,AddCircle.coe_add_period]

theorem basis_shift (n : ℤ) (x y : ℝ) : basis n (x+y) = basis n x * basis n y := by
  rw [basis_exp,basis_exp,basis_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem shift_phase (n : ℤ) (x y : ℝ) : basis n y * basis (-n) (x+y) = basis (-n) x := by
  rw [basis_shift,mul_left_comm,← basis_add,add_neg_cancel,basis_zero,mul_one]

theorem coeff_translate {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (n : ℤ) (y : ℝ) :
    coeff (fun x => f (x+y)) n = basis n y * coeff f n := by
  let W := fun x => basis (-n) x * (f x : ℂ)
  have hw : Function.Periodic W (2*π) := fun x => by
    simp only [W,basis_periodic (-n) x,hp x]
  have hv (x : ℝ) : basis (-n) x * (f (x+y) : ℂ) = basis n y * W (x+y) := by
    unfold W
    rw [← mul_assoc,shift_phase]
  have hs : (∫ x in (0:ℝ)..2*π, W (x+y)) = ∫ x in (0:ℝ)..2*π, W x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π)]
    simpa only [zero_add] using hw.intervalIntegral_add_eq y 0
  rw [integral_formula,integral_formula]
  simp_rw [hv]
  rw [intervalIntegral.integral_const_mul,hs,Complex.real_smul,Complex.real_smul]
  change _ = basis n y * (_ * ∫ x in (0:ℝ)..2*π, W x)
  ring

theorem coeff_scale (f : ℝ → ℝ) (a : ℝ) (n : ℤ) :
    coeff (fun x => a * f x) n = (a:ℂ) * coeff f n := by
  simp_rw [integral_formula,Complex.ofReal_mul,mul_left_comm (basis (-n) _) (a : ℂ)]
  rw [intervalIntegral.integral_const_mul,Complex.real_smul,Complex.real_smul,mul_left_comm]

theorem continuous_zero {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hz : ∀ n, coeff f n = 0) (x : ℝ) : f x = 0 := by
  have hc : Function.Periodic (fun x => (f x : ℂ)) (2*π) :=
    fun t => congrArg Complex.ofReal (hp t)
  have hl : Continuous hc.lift :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr hf.ofReal
  let F : C(AddCircle (2*π), ℂ) := ⟨hc.lift,hl⟩
  have he (t : ℝ) : F t = f t := hc.lift_coe _
  let _ : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  have eq (n : ℤ) : AddCircle.fourierCoeff F n = 0 := by
    rw [← hz n,AddCircle.fourierCoeff_eq_intervalIntegral F n 0,zero_add,integral_formula]
    simp_rw [he,smul_eq_mul]
    rfl
  have hs : Summable (AddCircle.fourierCoeff F) := by
    rw [show AddCircle.fourierCoeff F = fun _ => (0:ℂ) from funext eq]
    exact summable_zero
  have ht := (AddCircle.hasSum_fourier_series_apply_of_summable (f := F) hs
    (x : AddCircle (2*π))).tsum_eq
  simpa [eq,he] using ht.symm

theorem continuous_ext {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f (2*π)) (hq : Function.Periodic g (2*π))
    (he : ∀ n, coeff f n = coeff g n) : f = g := by
  funext x
  exact sub_eq_zero.mp (continuous_zero (f := fun y => f y - g y) (hf.sub hg) (hp.sub hq)
    (fun n => by rw [coeff_sub hf hg,he,sub_self]) x)

end DeGregorio.Fourier

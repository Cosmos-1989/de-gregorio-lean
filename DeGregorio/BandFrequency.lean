module
public import DeGregorio.PeriodicTransform
public import DeGregorio.FourierShift
public import DeGregorio.SineLimit

/-! # The Fourier coefficient at finite radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line
open Fourier

theorem basis_jump (n : ℤ) (t : ℝ) :
    basis n (-t) - basis n t = -2 * Complex.I * (sin ((n:ℝ)*t) : ℂ) := by
  rw [basis_exp,basis_exp,mul_neg,Complex.exp_ofReal_mul_I,Complex.exp_ofReal_mul_I,
    cos_neg,sin_neg,Complex.ofReal_neg]
  ring

theorem coeff_delta {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (n : ℤ) (t : ℝ) :
    coeff (fun x => delta f x t) n =
    -2 * Complex.I * coeff f n * (↑(sin ((n:ℝ)*t)/t) : ℂ) := by
  have he : (fun x => delta f x t) =
      fun x => t⁻¹ * (f (x+ -t) - f (x+t)) := by
    funext x
    rw [delta,sub_eq_add_neg x t,div_eq_inv_mul]
  have hc (u : ℝ) : Continuous (fun x => f (x+u)) := hf.comp (continuous_id.add continuous_const)
  rw [he,coeff_scale,coeff_sub (hc _) (hc _),coeff_translate hp,coeff_translate hp,
    ← sub_mul,basis_jump,Complex.ofReal_div,Complex.ofReal_inv,div_eq_mul_inv]
  ring

theorem band_fubini {f : ℝ → ℝ} {P b : ℝ} (h : Regular f P) (hb : 0 ≤ b) (n : ℤ) :
    coeff (band f b) n = ∫ t in (0:ℝ)..b, coeff (fun x => delta f x t) n := by
  let μ := (volume : Measure ℝ).restrict (Ioc (0:ℝ) (2*π))
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) b)
  let Z := fun x t => basis (-n) x * (delta f x t : ℂ)
  have hm : Measurable (Function.uncurry Z) := by
    have hd : Measurable (fun p : ℝ × ℝ => delta f p.1 p.2) :=
      ((h.cont.measurable.comp (measurable_fst.sub measurable_snd)).sub
        (h.cont.measurable.comp (measurable_fst.add measurable_snd))).div measurable_snd
    exact ((basis_continuous _).measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp hd)
  have hi : Integrable (Function.uncurry Z) (μ.prod ν) := by
    refine (integrable_const (μ := μ.prod ν) (2*P)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Function.uncurry,Z,norm_mul,basis_norm,one_mul,Complex.norm_real,norm_eq_abs]
    exact h.delta_le _ _
  have he := integral_integral_swap hi
  simp only [μ,ν,Z,← intervalIntegral.integral_of_le hb,← intervalIntegral.integral_of_le
    two_pi_pos.le] at he
  have hh (x : ℝ) : basis (-n) x * (band f b x : ℂ) =
      ∫ t in (0:ℝ)..b, basis (-n) x * (delta f x t : ℂ) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,band]
  simp_rw [integral_formula,hh]
  rw [he,Complex.real_smul]
  simp only [Complex.real_smul,intervalIntegral.integral_const_mul]

theorem band_coeff {f : ℝ → ℝ} {P b : ℝ} (h : Flux.Test f P) (hb : 0 ≤ b) (n : ℤ) :
    coeff (band f b) n = -2 * Complex.I * coeff f n * (scaledSine n b : ℂ) := by
  rw [band_fubini h.regular hb]
  simp_rw [coeff_delta h.cont h.periodic]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,scaledSine]

end DeGregorio.Line

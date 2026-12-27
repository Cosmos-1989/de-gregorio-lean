module
public import DeGregorio.FiniteDynamics

/-! # Orthogonal projection in a real energy pairing -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

variable {N : ℕ} {f g u : ℝ → ℝ} {c : ℝ}

theorem Supported.jet (h : Supported N f) (hf : SmoothDatum f) (k : ℕ) :
    Supported N (iteratedDeriv k f) := by
  intro n hn
  rw [Fourier.jet hf,h n hn,mul_zero]

theorem Projects.jet (h : Projects N c f g) (hf : SmoothDatum f) (hg : SmoothDatum g)
    (k : ℕ) : Projects N c (iteratedDeriv k f) (iteratedDeriv k g) := by
  intro n
  rw [Fourier.jet hg,Fourier.jet hf,h n]
  split
  · rw [mul_smul_comm]
  · exact mul_zero _

theorem Projects.contract (h : Projects N c f g) (hc : |c| ≤ 1)
    (hf : Continuous f) (hg : Continuous g) : mass g ≤ mass f := by
  apply compare hg hf
  intro n
  rw [h n]
  split
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  · simp

theorem disjoint_rate (hf : Continuous f) (hg : Continuous g)
    (h : ∀ n, coeff f n = 0 ∨ coeff g n = 0) : rate f g = 0 := by
  have hs := (parseval hf).add (parseval hg)
  have h₁ := (parseval (show Continuous (fun x => f x - g x) from hf.sub hg))
  have h₂ : mass (fun x => f x - g x) = mass f + mass g := by
    apply mul_left_cancel₀ (inv_pos.mpr two_pi_pos).ne'
    rw [mul_add]
    apply h₁.unique
    apply hs.congr_fun
    intro n
    rw [coeff_sub hf hg]
    rcases h n with e|e <;> simp [e]
  have e : mass (fun x => f x - g x) = mass f + mass g - rate f g := by
    have i : IntervalIntegrable (fun x => f x^2) volume 0 (2*π) :=
      (hf.pow 2).intervalIntegrable _ _
    have j : IntervalIntegrable (fun x => g x^2) volume 0 (2*π) :=
      (hg.pow 2).intervalIntegrable _ _
    have k : IntervalIntegrable (fun x => 2*f x*g x) volume 0 (2*π) :=
      ((continuous_const.mul hf).mul hg).intervalIntegrable _ _
    unfold mass rate
    rw [← intervalIntegral.integral_add i j,← intervalIntegral.integral_sub (i.add j) k]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp
    ring
  linarith only [e,h₂]

theorem coeff_real (f : ℝ → ℝ) (n : ℤ) (c : ℝ) :
    coeff (fun x => c*f x) n = c • coeff f n := by
  simp_rw [integral_formula, Complex.ofReal_mul,
    show ∀ x, basis (-n) x * (c * (f x:ℂ)) = c * (basis (-n) x * (f x:ℂ))
      from fun x => mul_left_comm _ _ _]
  rw [intervalIntegral.integral_const_mul, Complex.real_smul,Complex.real_smul,
    Complex.real_smul,mul_left_comm]

theorem Projects.rate_eq (h : Projects N c f g) (hs : Supported N u)
    (hf : Continuous f) (hg : Continuous g) (hu : Continuous u) :
    rate u g = c * rate u f := by
  have v := disjoint_rate hu (show Continuous (fun x => g x - c*f x) from
    hg.sub (continuous_const.mul hf)) (by
      intro n
      by_cases hn : n ∈ band N
      · right
        rw [coeff_sub hg (show Continuous (fun x => c*f x) from continuous_const.mul hf),
          coeff_real,h n,ite_eq_left hn,sub_self]
      · exact Or.inl (hs n hn))
  have i := (show Continuous (fun x => 2*u x*g x) from
    (continuous_const.mul hu).mul hg).intervalIntegrable (μ:=volume) 0 (2*π)
  have j := (show Continuous (fun x => 2*u x*f x) from
    (continuous_const.mul hu).mul hf).intervalIntegrable (μ:=volume) 0 (2*π)
  unfold rate at *
  simp_rw [mul_sub,show ∀ x, 2*u x*(c*f x) = c*(2*u x*f x) from
    fun x => mul_left_comm _ _ _] at v
  rw [intervalIntegral.integral_sub i (j.const_mul _),
    intervalIntegral.integral_const_mul] at v
  exact sub_eq_zero.mp v

end DeGregorio.Galerkin

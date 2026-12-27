module
public import DeGregorio.WindowChain
public import DeGregorio.RayProfile
public import DeGregorio.PeriodicRay

/-! # Testing a nonnegative mass after a signal-free interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

def factor (n : ℕ) := (2*exp 1)^(5/2:ℝ)*(3*exp 1*((n:ℝ)+1))
def price (n : ℕ) (l : ℝ) := factor n * l^2 * √l

theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; positivity

theorem price_pos (n : ℕ) {l : ℝ} (hl : 0 < l) : 0 < price n l :=
  mul_pos (mul_pos (factor_pos _) (sq_pos_of_pos hl)) (sqrt_pos.mpr hl)

theorem price_eq (n : ℕ) {l : ℝ} (hl : 0 < l) :
    price n l = (2*exp 1*l)^(5/2:ℝ)*(3*exp 1*((n:ℝ)+1)) := by
  rw [price,factor,Real.mul_rpow (by positivity) hl.le,
    show l^(5/2:ℝ) = l^2*√l by
      rw [show (5/2:ℝ)=2+1/2 by norm_num,rpow_add hl,rpow_ofNat,sqrt_eq_rpow]]
  ring

theorem mean_lower {F : ℝ → ℝ} (hc : Continuous F) {y d M : ℝ} (hd : 0 < d)
    (hm : ∀ t ∈ Icc (y-d) y, M ≤ F t) : M ≤ |Window.mean F y d| := by
  refine le_trans ?_ (le_abs_self _)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo (sub_le_self y hd.le)
    intervalIntegrable_const (hc.intervalIntegrable (μ:=volume) _ _)
    (fun t ht => hm t (Ioo_subset_Icc_self ht))
  rw [intervalIntegral.integral_const,sub_sub_cancel,smul_eq_mul,mul_comm] at he
  exact (le_div_iff₀ hd).mpr he

variable {f : ℝ → ℝ} {a l m : ℝ} {n : ℕ}

theorem start_zero (hz : ∀ t ∈ Icc (0:ℝ) a, f t = 0)
    {y : ℝ} (hy : exp y ≤ a) : |Window.mean (profile (5/2) f) y 1| ≤ 0 := by
  apply Window.mean_bound zero_lt_one
  intro t ht
  have h₁ : exp t ≤ a := (exp_le_exp.mpr ht.2).trans hy
  have h₂ : (∫ r in (0:ℝ)..exp t, f r) = 0 := by
    refine (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (exp_pos t).le]
    exact fun r hr => hz r (Icc_subset_Icc_right h₁ hr)
  rw [profile,h₂,zero_div,abs_zero]

theorem end_lower (hf : Continuous f) (hp : ∀ t, 0 ≤ f t) (hl : 0 < l) (hm : 0 ≤ m)
    (h : m ≤ mass (2*l) f) (n : ℕ) :
    m/(2*exp 1*l)^(5/2:ℝ) ≤ |Window.mean (profile (5/2) f) (log (2*l)+1) ((1/2:ℝ)^n)| := by
  refine mean_lower (profile_cont _ hf) (by positivity) (fun t ht => ?_)
  have h₁ : 2*l ≤ exp t := (log_le_iff_le_exp (by positivity)).mp
    (by linarith only [ht.1,pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (n:=n)])
  have h₂ := exp_le_exp.mpr ht.2
  rw [exp_add,exp_log (by positivity)] at h₂
  have he := h.trans (mass_mono hf hp (by positivity) h₁)
  exact div_le_div₀ (hm.trans he) he (by positivity)
    (Real.rpow_le_rpow (exp_pos t).le (by linarith only [h₂]) (by norm_num))

end DeGregorio.Tube

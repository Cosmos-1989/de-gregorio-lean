module
public import DeGregorio.ScaleFamily

/-!
# Substituting the terminal scales

The error is given before absorbing fixed factors into powers of
the large logarithm. Both the exponent gain and the number of
off-diagonal interactions are explicit.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Scale

theorem terminal_parameters {X T : ℝ} (hx : 1 ≤ X) (ht : 1 ≤ T) :
    0 < X^(-(1/1000):ℝ) ∧ X^(-(1/1000):ℝ) ≤ 1 ∧ 0 < (X^4)⁻¹ ∧ (X^4)⁻¹ ≤ T := by
  have hp := zero_lt_one.trans_le hx
  exact ⟨by positivity,rpow_le_one_of_one_le_of_nonpos hx (by norm_num),by positivity,
    (inv_le_one_of_one_le₀ (one_le_pow₀ hx)).trans ht⟩

def terminalCost (X U C V A T : ℝ) :=
  4*X^(2/1000:ℝ)*A + 8*U^2 +
    6*C^2*X^(-(1/2000):ℝ)*V*(1+3/2*(log T+4*log X))

theorem terminal_budget {X T V : ℝ} (hx : 1 ≤ X) (ht : 1 ≤ T) (hv : 0 ≤ V) (U C A : ℝ) :
    pairBudget (U*X) (C*√V) A (X^(-(1/1000):ℝ)) ((X^4)⁻¹) T ≤ terminalCost X U C V A T := by
  have hp := zero_lt_one.trans_le hx
  have hT := zero_lt_one.trans_le ht
  have hl : log (T/(X^4)⁻¹) = log T + 4*log X := by
    rw [div_inv_eq_mul,log_mul hT.ne' (by positivity),log_pow,Nat.cast_ofNat]
  have hs : √(X^(-(1/1000):ℝ)) = X^(-(1/2000):ℝ) := by
    rw [sqrt_eq_rpow,← rpow_mul hp.le]
    norm_num
  have hd : 4/(X^(-(1/1000):ℝ))^2 = 4*X^(2/1000:ℝ) := by
    rw [← rpow_mul_natCast hp.le,show -(1/1000:ℝ)*(↑(2:ℕ):ℝ) = -(2/1000) by norm_num,
      rpow_neg hp.le,div_inv_eq_mul]
  have hu : 4*(U*X)^2*X^(-(1/1000):ℝ)*(X^4)⁻¹ ≤ 4*U^2 := by
    rw [mul_inv_le_iff₀ (by positivity)]
    have he : X^(-(1/1000):ℝ) ≤ X^2 :=
      (terminal_parameters hx ht).2.1.trans (one_le_pow₀ hx)
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*(U*X)^2)).trans_eq (by ring)
  rw [pairBudget,remainder,hd,hl,hs,mul_pow C,sq_sqrt hv,terminalCost]
  linear_combination 2*hu

theorem terminal_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → ℝ} {f g : ι → ℝ → ℝ} {X T U C V A : ℝ}
    (hx : ∀ i, x i ∈ Icc 0 (2*π)) (hX : 1 ≤ X) (ht : 1 ≤ T) (hv : 0 ≤ V)
    (hf : Family x f (U*X) (C*√V) A T) (hg : Family x g (U*X) (C*√V) A T) :
    Mixed.rectangular x f g ≤ 151/(100*π) * (Mixed.localD f + Mixed.localD g)
      + 44*(Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)-1)*terminalCost X U C V A T := by
  obtain ⟨ha,hb,hc,hd⟩ := terminal_parameters hX ht
  have hn : 0 ≤ 44*(Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)-1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with he|he
    · simp [he]
    have h : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast he
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h)
  exact (all_centers hf hg hx ha hb hc hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (terminal_budget hX ht hv U C A) hn))

end DeGregorio.Scale

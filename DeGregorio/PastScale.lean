module
public import DeGregorio.Stretching

/-! # Integration at the backward scale -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

variable {T q R : ℝ}

theorem inv_square_cont (hq : 0 < q) :
    ContinuousOn (fun t => 1 / U T q t ^ 2) (Icc 0 T) := by
  have hc : Continuous (U T q) := by unfold U; fun_prop
  exact continuousOn_const.div (hc.pow 2).continuousOn
    (fun t ht => pow_ne_zero _ (denom_pos hq.le ht.2).ne')

theorem inv_square (ht : 0 ≤ T) (hq : 0 < q) :
    (∫ t in (0:ℝ)..T, 1/U T q t^2) ≤ 2/q := by
  have he := integral_le_boundary ht (g := fun t => (2/q)/U T q t)
    (inv_square_cont hq) (by
      intro t hs
      have hu : 0 < U T q t := denom_pos hq.le hs.2
      have hd : HasDerivAt (U T q) (1 * -1 * q/2) t := by
        convert ((((hasDerivAt_id' t).const_sub T).mul_const q).div_const 2).const_add 1 using 1
        · rfl
        ring
      refine ⟨_,(hasDerivAt_const t (2/q)).fun_div hd hu.ne',?_⟩
      field_simp
      linarith)
  rw [show U T q T = 1 by simp [U],div_one] at he
  have h₀ : 0 < U T q 0 := denom_pos hq.le ht
  exact he.trans (sub_le_self _ (by positivity))

theorem log_cut {r : ℝ} (hr : 0 < r) (hs : r ≤ 1) (hp : 0 < R) :
    r*(1+|log r|) ≤ (1+2*log R)*r + 1/R^2 := by
  have hl := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hr (pow_pos hp 2)))
  rw [log_inv,log_mul hr.ne' (pow_pos hp 2).ne',log_pow] at hl
  have he := mul_le_mul_of_nonneg_left hl hr.le
  rw [abs_of_nonpos (log_nonpos hr.le hs)]
  norm_num only [Nat.cast_ofNat] at he
  rw [mul_sub,show r*(r*R^2)⁻¹ = 1/R^2 by field_simp] at he
  linarith only [he,hr]

def bound (T q R d t : ℝ) := 1024*R*(1+2*log R)*d*(1/U T q t^2)+256/R

theorem bound_cont (hq : 0 < q) (R d : ℝ) :
    ContinuousOn (bound T q R d) (Icc 0 T) :=
  (continuousOn_const.mul (inv_square_cont hq)).add continuousOn_const

theorem bound_integral {d : ℝ} (ht : 0 ≤ T) (hs : T ≤ 1/100)
    (hq : 0 < q) (hr : 1024 ≤ R) (hd : 0 ≤ d)
    (he : 65536 * R * (1+log R) * d ≤ q) :
    (∫ t in (0:ℝ)..T, bound T q R d t) ≤ 1/8 := by
  have hp : 0 < R := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ R)
  unfold bound
  rw [intervalIntegral.integral_add
    (((inv_square_cont hq).intervalIntegrable_of_Icc ht).const_mul _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul]
  have hi := mul_le_mul_of_nonneg_left (inv_square ht hq)
    (show 0 ≤ 1024*R*(1+2*log R)*d by positivity)
  have h₁ : 1024*R*(1+2*log R)*d*(2/q) ≤ 1/16 := by
    rw [← mul_div_assoc,div_le_iff₀ hq]
    linarith only [he,mul_nonneg hp.le hd]
  have h₂ : T*(256/R) ≤ 1/16 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith
  linarith only [hi,h₁,h₂]

end DeGregorio.Material

module
public import DeGregorio.PastCharge

/-! # Time integral of the comparison function for strain differences -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material StrainTime Flow


def toll (Q V : ℝ → ℝ) (T R C k t : ℝ) :=
  (C*L R^2*(8/k))*load Q V T t+16/R

variable {Q P V : ℝ → ℝ} {m T R C k : ℝ} (h : Curve Q P m T)

include h

theorem toll_cont (hv : ContinuousOn V (Icc 0 T)) (R C k : ℝ) :
    ContinuousOn (toll Q V T R C k) (Icc 0 T) :=
  (continuousOn_const.mul (load_cont h hv)).add continuousOn_const

theorem toll_integral (ht : T ≤ 1) (hr : 1024 ≤ R) (hq : Q T ≤ 48*R)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hc : 1 ≤ C) (hk : 8192*C*L R^3 ≤ k) :
    (∫ t in (0:ℝ)..T, toll Q V T R C k t) ≤ 1/8 := by
  have h₀ : 1 ≤ R := by linarith
  have hp := zero_lt_one.trans_le h₀
  have hL : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg h₀)
  have hl := zero_lt_one.trans_le hL
  have hc' := zero_lt_one.trans_le hc
  have hk' : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hb : C*L R^2*(8/k)*(50*L R) ≤ 1/16 := by
    field_simp
    linarith only [hk,show 0 < C*L R^3 by positivity]
  have he : T*(16/R) ≤ 1/16 := by
    field_simp
    linarith only [ht,hr]
  have hi := ((load_cont h hv).intervalIntegrable_of_Icc (μ:=volume) h.time).const_mul
    (C*L R^2*(8/k))
  unfold toll
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  linarith only [hb,he,mul_le_mul_of_nonneg_left (load_sum h ht h₀ hq hv hn)
    (show 0 ≤ C*L R^2*(8/k) by positivity)]

theorem inverse_bounds (hr : 1 ≤ R) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t) :
    let N := inverseScale (base R) Q V T
    1 ≤ N ∧ R ≤ N*(Q T)^2 ∧ R^2*history Q V T ≤ N^3*(Q T)^4 := by
  have hf := right_mem_Icc.mpr h.time
  have hs := scale_bounds (base_one hr) (h.active T hf) (h.history_ge hn T hf)
  have he : R ≤ base R^162 := (base_eq hr).symm.le.trans
    (pow_le_pow_right₀ (base_one hr) (by decide))
  have hh : R^2 = base R^270 := by
    rw [show (270:ℕ) = 135*2 by decide,pow_mul,base_eq hr]
  exact ⟨hs.1,he.trans hs.2.1,(congrArg (fun x => x * history Q V T) hh).le.trans hs.2.2.2⟩

end DeGregorio.Boost

module
public import DeGregorio.ReserveRate

/-! # Cost of the first insertion and the smaller cutoff -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


def initialSlope (f : ℝ → ℝ) := 4 + supNorm (deriv f)

theorem initial_slope {f : ℝ → ℝ} (hf : SmoothDatum f) {z : ℝ} (hz : f z = 0) :
    4 ≤ initialSlope f ∧ ∀ x, |f x| ≤ initialSlope f*|x-z| := by
  refine ⟨le_add_of_nonneg_right (Fisher.sup_nonneg hf.derivative),fun x => ?_⟩
  have hd := hf.derivative
  have hi := lip_of_deriv (contDiff_infty_iff_deriv.mp hf.1).1 (supNorm_bound hd.1.continuous hd.2) x z
  rw [hz,sub_zero] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (abs_nonneg _))

theorem fine_allowance (f : ℝ → ℝ) (R : ℝ) :
    allowance f (fineCut R) ≤ 2*allowance f (cutoff R) := by
  unfold allowance fineCut
  rw [log_pow]
  norm_num
  have h₁ : 0 ≤ ∑' x : ℝ, Flux.slope f x ^ 2 := tsum_nonneg (fun _ => sq_nonneg _)
  have h₂ : 0 ≤ ∑' x : ℝ, Flux.slope f x := tsum_nonneg (fun x => (slope_bounds f x).1)
  linarith only [h₁,h₂]

namespace Plan

variable {U : ℝ} {f : ℝ → ℝ}
def opening (p : Plan f U) :=
  2*p.price + |Flux.energy f| + 17160*initialSlope f*5 + 17160*(4096*p.B)

def expense (p : Plan f U) (K : ℝ) :=
  2*exp (damping K)*(p.opening + damping K + fee p.P p.S*p.H + p.price)

end Plan

variable {w u X : Field} {V : ℕ → Field} {T z U R A K : ℝ} {p : Plan (w 0) U}

namespace Prepared
variable (h : Prepared w u X V T z U R A K p)
include h

theorem opening_bound (ha : R*A ≤ 1) :
    adjusted (V 0) w u X p.B R (radius A 0) 0 ≤ p.opening*size R := by
  have hi := left_mem_Icc.mpr h.stage.flow.time
  have hc := (h.insert.at_index h.series hi h.insert.start.le)
  have hv : radius A 0 = A := by simp [radius]
  rw [hv] at hc ⊢
  obtain ⟨hm,hs⟩ := initial_slope h.insert.gap.data h.insert.gap.zero
  have ht := hc.toNeedle.from_true p.profile h.insert.small hm (by rwa [hc.flow.final.initial z])
  have hs' := ht.energy_jump (hc.toNeedle.coefficient.trans
    ((true_carried hc.flow).coefficient_eq hc.flow).symm)
  have h₀ : 1 ≤ R := by linarith only [h.insert.spread.level]
  have hu := size_one h₀
  have hj := p.price_le h.high (zero_le_one : (0:ℝ) ≤ 1)
  rw [zero_mul,add_zero] at hj
  have hb := p.profile.pos
  have hf : 0 ≤ initialSlope (w 0) := by linarith only [hm]
  rw [adjusted,intervalIntegral.integral_same,sub_zero,reserve,Plan.opening]
  linarith only [hs',hj,fine_allowance (w 0) R,neg_le_abs (Flux.energy (w 0)),
    mul_le_mul_of_nonneg_left h.small hf,mul_le_mul_of_nonneg_left ha hb.le,
    le_mul_of_one_le_right (abs_nonneg (Flux.energy (w 0))) hu,
    le_mul_of_one_le_right hf hu,le_mul_of_one_le_right hb.le hu]

theorem forcing_bound :
    (∫ s in (0:ℝ)..T, forcing w u p K R s) ≤
      (damping K + fee p.P p.S*p.H + p.price)*size R := by
  have hi := (cost_cont h.stage.flow).intervalIntegrable_of_Icc (μ:=volume) h.stage.flow.time
  unfold forcing
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.div_const 2),
    intervalIntegral.integral_div,intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hh := zero_lt_one.trans_le p.H_one
  have hf := fee_pos p.pay.constant p.slope_one
  have hs := size_one (by linarith only [h.insert.spread.level] : 1 ≤ R)
  have hs' := zero_lt_one.trans_le hs
  have hd : 0 ≤ damping K := by unfold damping; positivity
  have he := mul_le_of_le_one_left
    (show 0 ≤ damping K+fee p.P p.S*(p.H*size R) by positivity)
    (by linarith only [h.insert.spread.expands.brief] : T ≤ 1)
  linarith only [he,le_mul_of_one_le_right hd hs,p.production h.stage h.high]

theorem integrated (ha : R*A ≤ 1) :
    IntervalIntegrable (production V X z R A) volume 0 T ∧
    (∫ s in (0:ℝ)..T, production V X z R A s) ≤ p.expense K * size R := by
  refine ⟨h.estimate.1,h.estimate.2.trans ?_⟩
  rw [Plan.expense,mul_assoc (2*exp (damping K))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [h.opening_bound ha,h.forcing_bound]

end Prepared
end DeGregorio.Material

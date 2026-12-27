module
public import DeGregorio.ShellCubic
public import DeGregorio.MomentPart

/-! # Three elementary weights for splitting the radial integral -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

def block : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))
def low (a : ℝ) : ℝ → ℝ := (Ioc 0 a).indicator (fun x => x^(-(1/2):ℝ))
def high (a : ℝ) : ℝ → ℝ := (Ioi a).indicator (fun x => (x^2)⁻¹)
def envelope (E U H M a t : ℝ) :=
  3 * (E * block t + U * low a t + H * high a t + M * high 1 t)

theorem block_integral : Integrable block ray ∧ (∫ t, block t ∂ray) = 1 := by
  refine ⟨((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const
    (C := (1:ℝ)) (s:=Ioc (0:ℝ) 1))).integrableOn,?_⟩
  rw [block,ray,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp

theorem low_integral {a : ℝ} (ha : 0 < a) :
    Integrable (low a) ray ∧ (∫ t, low a t ∂ray) = 2*√a := by
  have hi : IntervalIntegrable (fun t => t^(-(1/2):ℝ)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le] at hi
  refine ⟨((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn,?_⟩
  rw [low,ray,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self,
    Flux.root_eval ha.le]

theorem high_integral {a : ℝ} (ha : 0 < a) :
    Integrable (high a) ray ∧ (∫ t, high a t ∂ray) = a⁻¹ := by
  refine ⟨((integrable_indicator_iff measurableSet_Ioi).mpr
    (Moment.inverse_square ha)).integrableOn,?_⟩
  rw [high,ray,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi ha.le)]
  have he := integral_Ioi_rpow_of_lt (a:=-(2:ℝ)) (by norm_num) ha
  refine (setIntegral_congr_fun measurableSet_Ioi (g:=fun t : ℝ => t^(-(2:ℝ))) ?_).trans
    (he.trans ?_)
  · intro t ht
    dsimp only
    rw [Real.rpow_neg (ha.trans ht).le,Real.rpow_ofNat]
  rw [show -(2:ℝ)+1= -1 by norm_num,rpow_neg_one]
  ring

theorem envelope_integral {a : ℝ} (ha : 0 < a) (E U H M : ℝ) :
    Integrable (envelope E U H M a) ray ∧
      (∫ t, envelope E U H M a t ∂ray) = 3*(E + 2*U*√a + H/a + M) := by
  have hi := block_integral.1.const_mul E
  have hj := (low_integral ha).1.const_mul U
  have hk := (high_integral ha).1.const_mul H
  have hl := (high_integral zero_lt_one).1.const_mul M
  refine ⟨(((hi.add hj).add hk).add hl).const_mul _,?_⟩
  have h₂ : Integrable (fun t => E * block t + U * low a t) ray := hi.add hj
  have h₃ : Integrable (fun t => E * block t + U * low a t + H * high a t) ray := h₂.add hk
  unfold envelope
  rw [integral_const_mul,integral_add h₃ hl,integral_add h₂ hk,
    integral_add hi hj,integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,
    block_integral.2,(low_integral ha).2,(high_integral ha).2,(high_integral zero_lt_one).2,inv_one]
  ring

end DeGregorio.Shell

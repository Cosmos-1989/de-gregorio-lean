module
public import DeGregorio.StrainMoment
public import DeGregorio.ShellPayment

/-! # Common constants for the strain and dissipation budgets -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow StrainTime


namespace Seed

section
variable {f : ℝ → ℝ} {U z R : ℝ} {p : Plan f U} (d : Seed p z)

def allowance := 128+|U|+overhead (Fourier.mean f)+d.rate+4*p.limit+d.bill
def budget (R : ℝ) := d.allowance*L R^12

theorem provision : 1+d.rate ≤ d.allowance ∧ 4*p.limit ≤ d.allowance ∧
    d.bill ≤ d.allowance ∧ 128+|U|+overhead (Fourier.mean f) ≤ d.allowance := by
  unfold allowance
  have ha := overhead_pos (Fourier.mean f)
  have hb := d.rate_pos
  have hc := d.bill_one
  have hd := p.large
  have he := abs_nonneg U
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem allowance_one : 1 ≤ d.allowance :=
  (le_add_of_nonneg_right d.rate_pos.le).trans d.provision.1

theorem budget_grows (hr : d.threshold ≤ R) :
    d.allowance*L R ≤ d.budget R ∧ d.allowance*L R^3 ≤ d.budget R ∧
    1+d.rate*L R^12 ≤ d.budget R := by
  have hl := (d.scale hr).log_one
  have hp := zero_le_one.trans d.allowance_one
  exact ⟨mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) hp,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide)) hp,
    le_trans (by linarith only [one_le_pow₀ hl (n:=12)] :
      1+d.rate*L R^12 ≤ (1+d.rate)*L R^12)
        (mul_le_mul_of_nonneg_right d.provision.1 (zero_le_one.trans (one_le_pow₀ hl)))⟩

theorem budget_ge (hr : d.threshold ≤ R) : d.allowance ≤ d.budget R :=
  (le_mul_of_one_le_right (zero_le_one.trans d.allowance_one) (d.scale hr).log_one).trans
    (d.budget_grows hr).1

theorem budget_one (hr : d.threshold ≤ R) : 1 ≤ d.budget R :=
  d.allowance_one.trans (d.budget_ge hr)

end

variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)

variable {v : Field} (a : Witness w X v z R T (d.price R)
    (Seed.gamma (f:=w 0) (z:=z)) d.bill (d.strip X R))

include h e hr
theorem overhead_budget :
    along X (dx u) z 0 + overhead (Fourier.mean (w 0))*T ≤ d.budget R ∧
    StrainTime.price (Fourier.mean (w 0)) T (48*R) ≤ d.budget R := by
  have hx := (h.flow.first.initial z)
  have ht : T ≤ 1 := by linarith only [e.expands.brief]
  have hh := mul_le_of_le_one_right (overhead_pos (Fourier.mean (w 0))).le ht
  have ha := d.provision.2.2.2
  have hp := (d.scale hr).level
  constructor
  · rw [along,hx]
    linarith only [ha,hh,h.start z d.zero,le_abs_self (dx u 0 z),le_abs_self U,d.budget_ge hr]
  unfold StrainTime.price
  rw [log_mul (by norm_num) hp.ne']
  have hl := log_le_sub_one_of_pos (show 0 < 1+T by linarith only [h.flow.time])
  have hv := (d.budget_grows hr).1
  have hg := le_mul_of_one_le_left (log_nonneg (by linarith only [e.level] : 1 ≤ R)) d.allowance_one
  unfold L at hv
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48),hl,ht,ha,abs_nonneg U,hh,hv,hg]

theorem baseline :
    (∫ t in (0:ℝ)..T, Shell.baseline w t) ≤ d.budget R*base R^54 := by
  have hu := (p.bounds h (d.range hr).1).2
  have hi (t) (_ : t ∈ Icc 0 T) : Shell.baseline w t ≤ 4*energy w t := by
    unfold Shell.baseline energy
    linarith only [pow_le_pow_right₀ (Fisher.mass_ge (w t)) (by decide : 2 ≤ 3),
      show 0 ≤ (Ray.dissipation (w t)).toReal from ENNReal.toReal_nonneg]
  have hb := intervalIntegral.integral_mono_on h.flow.time
    ((Shell.baseline_cont h.flow.final.hw).intervalIntegrable _ _) (hu.1.const_mul 4) hi
  rw [intervalIntegral.integral_const_mul] at hb
  have hl := (d.scale hr).log_pos
  have hr' : 1 ≤ R := by linarith only [e.level]
  have hp := zero_lt_one.trans_le (base_one hr')
  have hv := mul_le_mul_of_nonneg_right d.provision.2.1 (show 0 ≤ L R^3 by positivity)
  have hs := mul_le_mul_of_nonneg_right (hv.trans (d.budget_grows hr).2.1)
    (pow_nonneg hp.le 54)
  have hc := hu.2
  rw [size_eq hr'] at hc
  linarith only [hb,hs,hc]

omit h in
include a in
theorem auxiliary :
    (∫ t in (0:ℝ)..T, draw v t) ≤ d.budget R*base R^54 := by
  have hr' : 1 ≤ R := by linarith only [e.level]
  have hl := (d.scale hr).log_pos
  have hd := a.total
  rw [size_eq hr',← mul_assoc] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right d.provision.2.2.1 (by positivity)).trans
      (d.budget_grows hr).2.1) (pow_nonneg (zero_le_one.trans (base_one hr')) _))

end Seed
end DeGregorio.Material

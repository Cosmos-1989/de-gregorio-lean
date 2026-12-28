module
public import DeGregorio.SignalPrice

/-! # Integration on a common scale for the two bootstrap steps -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


variable {T R P L₀ C E B : ℝ} {F D V A : ℝ → ℝ}

theorem integrate_rate (ht : 0 ≤ T) (hT : T ≤ 1) (hp : 0 ≤ P) (hr : R ≤ P)
    (hl : 0 ≤ L₀) (hc : 0 ≤ C) (he : 0 ≤ E)
    (h₀ : |F 0| ≤ L₀*R) (hf : |F T| ≤ L₀*R)
    (hd : IntervalIntegrable D volume 0 T) (hv : IntervalIntegrable V volume 0 T)
    (ha : IntervalIntegrable A volume 0 T) (hb : (∫ t in (0:ℝ)..T, A t) ≤ B*P)
    (hg : (∫ t in (0:ℝ)..T, D t) = F T-F 0)
    (hh : ∀ t ∈ Icc 0 T, D t + gap*V t ≤ C*P + E*A t) :
    (∫ t in (0:ℝ)..T, V t) ≤ ((2*L₀+C+E*B)/gap)*P := by
  have hi := intervalIntegral.integral_mono_on ht
    (hd.add (hv.const_mul gap)) (intervalIntegrable_const.add (ha.const_mul E)) hh
  rw [intervalIntegral.integral_add hd (hv.const_mul gap),
    intervalIntegral.integral_add intervalIntegrable_const (ha.const_mul E),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,hg,sub_zero,smul_eq_mul] at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ gap_pos]
  linarith only [hi,(abs_le.mp h₀).2,(abs_le.mp hf).1,mul_le_mul_of_nonneg_left hb he,
    mul_le_mul_of_nonneg_left hr hl,mul_le_of_le_one_left (mul_nonneg hc hp) hT]

variable {w u X : Field} {T c K₀ K₁ z t : ℝ} {Z : Finset ℝ}
    (h : RegularFlow w u X T) (hz : ∀ i ∈ Z, w 0 i = 0)
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)

include h hz hc hk hb

theorem total_payment {A : Finset ℝ} {M W : ℝ}
    (hT : T ≤ 1) (hw : 1 ≤ W) (hm : 0 ≤ M)
    (hr : ∀ t ∈ Icc 0 T, current w X c K₀ K₁ t ≤ R)
    (hp : R*L R ≤ P)
    (hs : ∀ t ∈ Icc 0 T, Selection (w t) (X t) Z A (X t c) W)
    (hz' : ∀ i ∈ A, w 0 i = 0)
    (hu : ∀ t ∈ Icc 0 T, mass (w t)^2 ≤ M*P)
    (hi : IntervalIntegrable (activity w X A) volume 0 T)
    (ht : (∫ s in (0:ℝ)..T, activity w X A s) ≤ B*P) :
    (∫ s in (0:ℝ)..T, signal w u X c K₀ K₁ Z s) ≤ allowance (w 0) c Z K₁ W M B * P := by
  have hl := left_mem_Icc.mpr h.time
  have hf := right_mem_Icc.mpr h.time
  have hg := h.uniform_levels hc hk hb T hf
  have hn := hg.one.trans (hr T hf)
  have hj := k_one hg
  have hP := level_scale hn hp
  refine integrate_rate h.time hT ((zero_le_one.trans hn).trans hP) hP
    (margin_nn h.profile_initial hj Z) (expense_nn h.profile_initial hj hw hm c Z)
    (multiplicity_nn Z) (balance_abs (h.shrink hl) hz hc hk hb (hr 0 hl))
    (balance_abs h hz hc hk hb (hr T hf)) ((drift_cont h hz c).intervalIntegrable_of_Icc h.time)
    ((signal_cont h hz hc hk K₁).intervalIntegrable_of_Icc h.time) hi ht
    (drift_integral h hz hc) ?_
  intro s h'
  have he := dissipation (h.shrink h') hz hc hk hb (hr s h') hw (hs s h')
  rw [price_eq (h.shrink h') hz'] at he
  exact he.trans (price_scale h.profile_initial hj hw hn hp (hu s h') Z)

end DeGregorio.Crossing

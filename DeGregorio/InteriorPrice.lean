module
public import DeGregorio.QuarterStrain
public import DeGregorio.TipLower

/-! # Integrating the source error at the fourth-root modulus -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {v q : ℝ → ℝ} {K U W a r R : ℝ}

theorem quarter_integral (ha : 0 ≤ a) :
    IntegrableOn (fun r => r^(-(3/4):ℝ)) (Ioc (0:ℝ) a) ∧
    (∫ r in Ioc (0:ℝ) a, r^(-(3/4):ℝ)) = 4*√(√a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)),?_⟩
  rw [← intervalIntegral.integral_of_le ha,integral_rpow (Or.inl (by norm_num)),
    show -(3/4:ℝ)+1 = 1/4 by norm_num,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),
    sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul ha,show (1/2:ℝ)*(1/2)=1/4 by norm_num]
  ring

theorem quarter_point (hv : Continuous v) (hq : Continuous q) (hk : 0 ≤ K)
    (hr : 0 < r) (hb : ∀ x, |bracket q x r| ≤ 2*(80*K*√(√r)))
    (hm : mass v r ≤ U*r^3) :
    ‖inner v q r‖ ≤ 160*K*U*r^(-(3/4):ℝ) := by
  refine ((inner_bound ..).trans (major_le hv hq hb)).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity :
      0 ≤ 2*(80*K*√(√r)))) (by positivity : 0 ≤ r^4)).trans_eq ?_)
  have hs : √(√r) = r*r^(-(3/4):ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hr.le]
    rw [show r*r^(-(3/4):ℝ) = r^(1:ℝ)*r^(-(3/4):ℝ) by rw [Real.rpow_one]]
    rw [← rpow_add hr]
    norm_num
  rw [hs]
  field_simp
  ring

theorem price_inner (hv : SmoothDatum v) (hq : Continuous q)
    (hi : IntegrableOn (inner v q) (Ioi 0)) (hk : 0 ≤ K)
    (ha : a ∈ Ioc (0:ℝ) 1) (hm : ∀ r ∈ Ioc (0:ℝ) 1, mass v r ≤ U*r^3)
    (hb : ∀ r ∈ Ioc (0:ℝ) 1, ∀ x, |bracket q x r| ≤ 2*(80*K*√(√r)))
    (hw : ∀ x, |q x| ≤ W) :
    |interior v q 0| ≤ 160*K*U*(4*√(√a)) + 4*W*ordered v a := by
  have hh := hi.mono_set (show Ioc 0 a ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hj := hi.mono_set (Ioi_subset_Ioi ha.1.le)
  have hd : Disjoint (Ioc 0 a) (Ioi a) := disjoint_left.mpr fun _ hx hy =>
    (not_lt_of_ge hx.2) hy
  obtain ⟨_,p⟩ := profile_of_smooth hv
  obtain ⟨hl,he⟩ := quarter_integral ha.1.le
  rw [Flux.interior,← Ioc_union_Ioi_eq_Ioi ha.1.le,
    setIntegral_union hd measurableSet_Ioi hh hj,← he,← integral_const_mul,p.ordered_eq ha.1,
    ← integral_const_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hh.integrable.norm
      (hl.integrable.const_mul _) measurableSet_Ioc (fun r hr => ?_))
    have hr' : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.trans ha.2⟩
    exact quarter_point hv.1.continuous hq hk hr.1 (hb r hr') (hm r hr')
  rw [← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hj.integrable.norm
    ((p.ordered_tail ha.1).integrable.const_mul _) measurableSet_Ioi (fun r hr => ?_))
  exact ((inner_bound ..).trans (major_le hv.1.continuous hq
    (bracket_uniform hq hw (ha.1.trans hr)))).trans_eq (by ring)

def fineCut (R : ℝ) := cutoff R ^ 2

theorem fine_le (hr : 1024 ≤ R) : fineCut R ≤ cutoff R := by
  have h := cutoff_fine hr
  rw [fineCut,sq]
  exact mul_le_of_le_one_left h.pos.le (by linarith only [h.cap])

theorem fine_ok (hr : 1024 ≤ R) : Fine R (fineCut R) := by
  have h := cutoff_fine hr
  exact ⟨h.level,pow_pos h.pos _,(fine_le hr).trans h.cap,
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (fine_le hr))
      (mul_nonneg (by norm_num) h.level)).trans h.small⟩

theorem fine_quarter (hr : 1024 ≤ R) : R^3*√(√(fineCut R)) ≤ 1 := by
  have h := cutoff_fine hr
  have hp : 0 < R := by linarith
  rw [fineCut,sqrt_sq h.pos.le,cutoff,sqrt_inv,show R^10=(R^5)^2 by ring,sqrt_sq (by positivity),
    ← div_eq_mul_inv,div_le_one (by positivity)]
  exact pow_le_pow_right₀ (by linarith) (by decide)

end DeGregorio.Material

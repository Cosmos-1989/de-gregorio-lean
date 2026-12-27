module
public import DeGregorio.RayEnergy
public import DeGregorio.Interval

/-!
# A scale-independent bound for changing a local mean

Compare an interval with its left neighbor. The factor from
integrating over a square of side d cancels the factor d⁻²
in the lower bound for the dissipation kernel.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Window
open Ray

theorem sinh_bound {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) : sinh x ≤ exp 1*x := by
  have he : sinh x = exp x * ((1-exp (-(2*x)))/2) := by
    rw [sinh_eq,mul_div_assoc',mul_sub,mul_one,← exp_add,show x + -(2*x) = -x by ring]
  rw [he]
  exact (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-(2*x))] :
    (1-exp (-(2*x)))/2 ≤ x) (exp_pos x).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) hx)

theorem kernel_lower {d h : ℝ} (_hd : 0 < d) (hu : d ≤ 1)
    (hh : |h| ≤ 2*d) (hn : h ≠ 0) :
    1 ≤ (2*exp 1*d)^2*k h := by
  have hp := sinh_ne_zero.mpr (show h/2 ≠ 0 by positivity)
  have hs : |sinh (h/2)| ≤ exp 1*d := by
    rw [abs_sinh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (sinh_bound (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ht := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at ht
  rw [k,← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hv := mul_le_mul_of_nonneg_left (one_le_cosh (h/2)) (sq_nonneg (2*exp 1*d))
  linarith only [ht,hv]

def region (y d : ℝ) := Ioc (y-d) y ×ˢ Ioc (y-d-d) (y-d)
def test (F : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) := 2*c*(F p.1-F p.2)-c^2
def mean (F : ℝ → ℝ) (y d : ℝ) := (∫ t in y-d..y, F t)/d

theorem test_le (F : ℝ → ℝ) (c : ℝ) {y d : ℝ} (hd : 0 < d) (hu : d ≤ 1)
    (p : ℝ × ℝ) (hp : p ∈ region y d) :
    test F c p ≤ (2*exp 1*d)^2 * energyDensity F p := by
  have hl : 0 < p.1-p.2 := sub_pos.mpr (hp.2.2.trans_lt hp.1.1)
  have hh : |p.1-p.2| ≤ 2*d := by
    rw [abs_of_pos hl]
    linarith only [hp.1.2,hp.2.1]
  have he := mul_le_mul_of_nonneg_left (kernel_lower hd hu hh hl.ne') (sq_nonneg (F p.1-F p.2))
  rw [test,energyDensity]
  linarith only [he,sq_nonneg (F p.1-F p.2-c)]

theorem test_int {F : ℝ → ℝ} (hc : Continuous F) (c y d : ℝ) :
    IntegrableOn (test F c) (region y d) plane := by
  have h : Continuous (test F c) := by unfold test; fun_prop
  exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem test_value {F : ℝ → ℝ} (hc : Continuous F) (c y : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ p in region y d, test F c p ∂plane) = d^2*(2*c*(mean F y d-mean F (y-d) d)-c^2) := by
  have he := test_int hc c y d
  rw [region,plane,setIntegral_prod _ he]
  have ha : y-d ≤ y := by linarith
  have hb : y-d-d ≤ y-d := by linarith
  simp only [← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb,test]
  have hi (x : ℝ) : (∫ t in y-d-d..y-d, 2*c*(F x-F t)-c^2) =
      2*c*(d*F x - ∫ t in y-d-d..y-d, F t) - d*c^2 := by
    rw [intervalIntegral.integral_sub
      ((show Continuous (fun t => 2*c*(F x-F t)) by fun_prop).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_const,sub_sub_cancel,smul_eq_mul,
      smul_eq_mul]
  simp_rw [hi]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun x => 2*c*(d*F x - ∫ t in y-d-d..y-d, F t)) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((show Continuous (fun x => d*F x) by fun_prop).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral.integral_const,sub_sub_cancel,smul_eq_mul,smul_eq_mul,mean,mean]
  field_simp

theorem adjacent {F : ℝ → ℝ} (hc : Continuous F) (hf : D F ≠ ⊤)
    (y : ℝ) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    |mean F y d - mean F (y-d) d| ≤ 2*exp 1*√(D F).toReal := by
  let c := mean F y d - mean F (y-d) d
  have hi := (finite_iff hc.measurable).mp hf
  have hb := setIntegral_mono_on (test_int hc c y d)
    (hi.const_mul ((2*exp 1*d)^2)).integrableOn
    (measurableSet_Ioc.prod measurableSet_Ioc) (test_le F c hd hu)
  have he := setIntegral_le_integral (s := region y d) hi
    (Eventually.of_forall (energy_nonneg F))
  rw [test_value hc c y hd,integral_const_mul] at hb
  rw [D_value hc.measurable] at he
  have hj := hb.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  change d^2 * (2*c*c-c^2) ≤ _ at hj
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt ENNReal.toReal_nonneg]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  change d^2 * c^2 ≤ _
  linarith only [hj]

end DeGregorio.Window

module
public import DeGregorio.PastStrain

/-! # Quadratic stretching and the backward scale at an expanding zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow Flat

structure Expansion (w u X : Field) (T z : ℝ) : Prop where
  flow : RegularFlow w u X T
  short : Short w T
  active : ∀ t ∈ Icc 0 T, 1 ≤ dx u t (X t z)

def U (T q t : ℝ) := 1 + (T-t)*q/2

theorem U_one {t T q : ℝ} (hq : 0 ≤ q) (ht : t ≤ T) : 1 ≤ U T q t :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr ht) hq) (by norm_num))

theorem exp_half {s : ℝ} (hs : s ≤ 1/2) : exp s ≤ 2 :=
  (exp_le_exp.mpr hs).trans
    ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem mean_cost {T m : ℝ} (ht : 0 ≤ T) (hb : T ≤ horizon m) :
    m^2*T ≤ 1/100 := by
  unfold horizon at hb
  rw [le_div_iff₀ (by positivity)] at hb
  linarith only [hb,ht]

namespace Expansion
variable {w u X : Field} {T z : ℝ} (e : Expansion w u X T z)
include e

theorem shrink {t : ℝ} (ht : t ∈ Icc 0 T) : Expansion w u X t z :=
  ⟨e.flow.shrink ht,e.short.shrink ht.2,fun v hv => e.active v (Icc_subset_Icc_right ht.2 hv)⟩

theorem strain : 1 ≤ dx u T (X T z) := e.active T (right_mem_Icc.mpr e.flow.time)

theorem brief : T ≤ 1/100 := e.short.1.trans (horizon_bounds _).2.1

theorem monotone : MonotoneOn (fun t => dx X t z) (Icc 0 T) := by
  intro s hs t ht hst
  have hc := e.flow.final.hu.space_smooth.along e.flow.final.smooth z
  change dx X s z ≤ dx X t z
  rw [(e.flow.shrink hs).jac_exp,(e.flow.shrink ht).jac_exp,exp_le_exp]
  apply intervalIntegral.integral_mono_interval le_rfl hs.1 hst _ (hc.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := t))] with v hv
  exact zero_le_one.trans (e.active v ⟨hv.1.le,hv.2.trans ht.2⟩)

theorem jac_one : 1 ≤ dx X T z := by
  have h := e.monotone (left_mem_Icc.mpr e.flow.time) (right_mem_Icc.mpr e.flow.time) e.flow.time
  simpa only [e.flow.initial_jets.1] using h

theorem backward (t : ℝ) (ht : t ∈ Icc 0 T) :
    dx X t z * U T (dx u T (X T z)) t ^ 2 ≤ 2 * dx X T z := by
  let q := along X (dx u) z
  let m := Fourier.mean (w 0)
  have hc : Continuous q := e.flow.final.hu.space_smooth.along e.flow.final.smooth z
  have hq : 1 ≤ q T := e.strain
  have hu : 0 < U T (q T) t := denom_pos (zero_le_one.trans hq) ht.2
  have hi : 2*log (U T (q T) t)-m^2*(T-t)^2/4 ≤ ∫ s in t..T, q s :=
    ((e.flow.upper z).restrict ht.1 le_rfl).earlier_integral ht.2 hc
      (fun v hv => e.active v (Icc_subset_Icc_left ht.1 hv))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t T) (μ := volume)
  have hd : T-t ≤ horizon m := (sub_le_self T ht.1).trans e.short.1
  have hk := mean_cost (sub_nonneg.mpr ht.2) hd
  have hf := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ht.2)
  have he : m^2*(T-t)^2/4 ≤ 1/2 := by linarith only [hf,ht.1,e.brief]
  have hb : (∫ s in (0:ℝ)..t, q s) + 2*log (U T (q T) t) ≤
      1/2 + ∫ s in (0:ℝ)..T, q s := by linarith only [hadd,hi,he]
  have hx := exp_le_exp.mpr hb
  rw [exp_add,exp_add,show exp (2*log (U T (q T) t)) = U T (q T) t ^ 2 by
    rw [two_mul,exp_add,exp_log hu,sq]] at hx
  rw [(e.flow.shrink ht).jac_exp,e.flow.jac_exp]
  exact hx.trans (mul_le_mul_of_nonneg_right (exp_half le_rfl) (exp_pos _).le)

theorem quadratic :
    dx u T (X T z)^2 ≤ 2 * dx u 0 z ^ 2 * dx X T z := by
  let q := along X (dx u) z
  let m := Fourier.mean (w 0)
  have hc : Continuous q := e.flow.final.hu.space_smooth.along e.flow.final.smooth z
  have hv (t) (ht : t ∈ Icc 0 T) : 1 ≤ q t := e.active t ht
  have hp (t) (ht : t ∈ Icc 0 T) := zero_lt_one.trans_le (hv t ht)
  have hi := integral_le_boundary e.flow.time (g := fun t => -(2*log (q t)))
    (f := fun t => -(q t + m^2)) (hc.add continuous_const).neg.continuousOn (by
      intro t ht
      obtain ⟨d,hd,hd'⟩ := e.flow.upper z t ht
      change HasDerivAt q d t at hd
      change d ≤ (q t^2+m^2)/2 at hd'
      refine ⟨_,((hd.log (hp t ht).ne').const_mul 2).fun_neg,?_⟩
      have hq := hp t ht
      field_simp
      linarith only [hd',mul_le_mul_of_nonneg_left (hv t ht) (sq_nonneg m)])
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add
    (hc.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,sub_zero] at hi
  have hm : m^2*T ≤ 1/100 := mean_cost e.flow.time e.short.1
  have he : 2*log (q T) ≤ 1/2 + 2*log (q 0) + ∫ s in (0:ℝ)..T, q s := by
    linarith only [hi,hm]
  have hex := exp_le_exp.mpr he
  have conv (t) (ht : t ∈ Icc 0 T) : exp (2*log (q t)) = q t^2 := by
    rw [two_mul,exp_add,exp_log (hp t ht),sq]
  rw [exp_add,exp_add,conv T (right_mem_Icc.mpr e.flow.time),
    conv 0 (left_mem_Icc.mpr e.flow.time),show q 0 = dx u 0 z by
      simp only [q,along,e.flow.final.initial]] at hex
  rw [e.flow.jac_exp]
  exact hex.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (exp_half le_rfl) (sq_nonneg _)) (exp_pos _).le)

end Expansion
end DeGregorio.Material

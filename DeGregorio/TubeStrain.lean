module
public import DeGregorio.TubeBand

/-! # The pressure-producing sign mass directly bounds positive strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

open Line

variable {w q : ℝ → ℝ} {P z K b : ℝ}

theorem primitive (hw : Flux.Test w P) (z b : ℝ) :
    |accumulated w z b| ≤ 2*Fisher.mass w := by
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos b 0
  rw [zero_add] at hn
  let u := b-n • (2*π)
  have hu : u ∈ Ico 0 (2*π) := hn
  have hper : Function.Periodic (fun x => |w x|) (2*π) := fun x => congrArg abs (hw.periodic x)
  have he (a c : ℝ) (ha : a ≤ c) (hl : c-a ≤ 2*π) :
      |∫ x in a..c, w x| ≤ Fisher.mass w := by
    have hi := Fisher.window_le_period hper (fun x => abs_nonneg _)
      (fun l r _ => hw.cont.abs.intervalIntegrable l r) 0 ha hl
    rw [zero_add] at hi
    exact (intervalIntegral.abs_integral_le_integral_abs ha).trans
      (hi.trans (le_add_of_nonneg_left zero_le_one))
  have hl : Continuous (fun t => w (z-t)) := hw.cont.comp (continuous_const.sub continuous_id)
  have hr : Continuous (fun t => w (z+t)) := hw.cont.comp (continuous_const.add continuous_id)
  rw [← (hw.pair_periodic z).sub_zsmul_eq n,accumulated]
  change |∫ t in (0:ℝ)..u, w (z-t) - w (z+t)| ≤ _
  rw [intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_zero,add_zero,two_mul]
  exact (abs_sub _ _).trans (add_le_add (he _ _ (by linarith [hu.1]) (by linarith [hu.2]))
    (he _ _ (by linarith [hu.1]) (by linarith [hu.2])))

theorem tail (hw : Flux.Test w P) (z : ℝ) (hb : 0 < b) :
    |transform w z - band w b z| ≤ 4*Fisher.mass w / b := by
  refine le_of_tendsto (((hw.transform_limit z).sub_const (band w b z)).abs) ?_
  filter_upwards [eventually_ge_atTop b] with s hs
  rw [band,band,← intervalIntegral.integral_add_adjacent_intervals
    (hw.regular.delta_int z 0 b) (hw.regular.delta_int z b s),add_sub_cancel_left]
  exact (primitive_tail (hw.pair_cont z) (hw.pair_deriv z) (primitive hw z) hb hs).trans_eq
    (by ring)

theorem strain (hw : SmoothDatum w) (hq : Continuous q) (hp : Function.Periodic q (2*π))
    (hh : Hilbert w q) (hb : 0 < b)
    (h : ∀ t ∈ Ioc (0:ℝ) b, Shell.testedMass w z t ≤ K*t^2) :
    π*q z ≤ 4*Fisher.mass w / b + 2*K*b := by
  obtain ⟨P,t⟩ := Flux.test_of_smooth hw
  rw [Fisher.transform_eq t hq hp hh]
  linarith only [(abs_le.mp (tail t z hb)).2,band_upper t hb h]

end DeGregorio.Tube

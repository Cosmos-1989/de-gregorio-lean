module
public import DeGregorio.MovingFrame
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Every smooth local solution agrees with the normalized one up to translation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio.Gauge

def average (u : Field) (t : ℝ) := (2*π)⁻¹ * ∫ x in (0:ℝ)..2*π, u t x

def drift (u : Field) (t : ℝ) := ∫ s in (0:ℝ)..t, average u s

variable {u v w r : Field} {J : Set ℝ} {f : ℝ → ℝ} {T : ℝ}

theorem average_smooth (hu : Smooth u) : ContDiff ℝ ∞ (average u) := by
  have hi : ContDiff ℝ ∞ (fun t => ∫ x in (0:ℝ)..2*π, u t x) :=
    ContDiff.parametric_intervalIntegral hu
  exact contDiff_const.mul hi

theorem drift_deriv (hu : Smooth u) (t : ℝ) :
    HasDerivAt (drift u) (average u t) t := by
  have hc := (average_smooth hu).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem drift_smooth (hu : Smooth u) : ContDiff ℝ ∞ (drift u) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (drift_deriv hu t).differentiableAt,?_⟩
  rw [show deriv (drift u) = average u from funext fun t => (drift_deriv hu t).deriv]
  exact average_smooth hu

theorem drift_zero (u : Field) : drift u 0 = 0 := by simp [drift]

theorem zero_mean (hu : Smooth u) (pu : Periodic u) (t : ℝ) :
    (∫ x in (0:ℝ)..2*π, speed (drift u) u t x) = 0 := by
  have hc : Continuous (fun x => u t (x+drift u t)) :=
    (hu.space t).continuous.comp (continuous_id.add continuous_const)
  have he : (∫ x in (0:ℝ)..2*π, u t (x+drift u t)) = ∫ x in (0:ℝ)..2*π, u t x := by
    rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (2*π)]
    simpa only [zero_add] using (pu t).intervalIntegral_add_eq (drift u t) 0
  unfold speed
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    he,intervalIntegral.integral_const,sub_zero,smul_eq_mul,(drift_deriv hu t).deriv,
    average,mul_inv_cancel_left₀ two_pi_pos.ne',sub_self]

theorem at_endpoint (h : Solution f w u) (he : ∀ t ∈ uIcc 0 T, EvolvesAt v r t)
    (h₀ : v 0 = f) (x : ℝ) :
    v T x = w T (x-drift r T) ∧ r T x = u T (x-drift r T) + average r T := by
  have hv := he T right_mem_uIcc
  have ht := drift_smooth hv.hu
  have hi : move (drift r) v 0 = w 0 := by
    funext y
    rw [move,drift_zero,add_zero,h₀,h.initial]
  obtain ⟨hw,hu⟩ := Energy.unique_at T (fun t hs => transport (he t hs) ht)
    (fun t _ => h.evolvesAt t) (fun t _ => zero_mean hv.hu hv.pu t)
    (fun t _ => h.normalized t) hi
  have hw' := congrFun hw (x-drift r T)
  have hu' := congrFun hu (x-drift r T)
  rw [move,sub_add_cancel] at hw'
  rw [speed,sub_add_cancel,(drift_deriv hv.hu T).deriv] at hu'
  exact ⟨hw',sub_eq_iff_eq_add.mp hu'⟩

theorem agree (h : Solution f w u) (e : OnStrip J v r) (h₀ : v 0 = f)
    (ho : IsOpen J) (hj : OrdConnected J) (hz : 0 ∈ J) (ht : T ∈ J) (x : ℝ) :
    v T x = w T (x-drift r T) ∧ r T x = u T (x-drift r T) + average r T := by
  obtain ⟨V,R,he,hv,hr⟩ := representatives e ho hj hz ht
  have ha : drift R T = drift r T := intervalIntegral.integral_congr
    (fun t hh => by rw [average,average,hr hh])
  have hR : average R T = average r T := by rw [average,average,hr right_mem_uIcc]
  have heq := at_endpoint h he ((hv left_mem_uIcc).trans h₀) x
  rwa [hv right_mem_uIcc,hr right_mem_uIcc,ha,hR] at heq

end DeGregorio.Gauge

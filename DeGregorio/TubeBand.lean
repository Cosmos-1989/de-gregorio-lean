module
public import DeGregorio.TubeBudget
public import DeGregorio.FisherStrain

/-! # Signed Hilbert bands estimated by the tested mass alone -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

open Line

variable {w : ℝ → ℝ} {P z K b : ℝ}

theorem tested_dominates (hw : Continuous w) (z : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    accumulated w z s ≤ Shell.testedMass w z s := by
  have hc : Continuous (current w z) := hw.comp (continuous_const.add continuous_id)
  have hd : Continuous (turn (current w z)) := (hc.comp continuous_id.neg).neg
  have he : Continuous (diffPair w z) := by unfold diffPair; fun_prop
  rw [tested_eq,mass,mass,← intervalIntegral.integral_add
    ((Shell.neg_cont hc).intervalIntegrable _ _) ((Shell.neg_cont hd).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on hs (he.intervalIntegrable _ _)
    (((Shell.neg_cont hc).intervalIntegrable _ _).add ((Shell.neg_cont hd).intervalIntegrable _ _))
  intro t _
  simp only [Shell.neg,turn,current,neg_neg,diffPair,← sub_eq_add_neg]
  linarith only [le_max_left (w (z-t)) 0,le_max_left (-w (z+t)) 0]

theorem avg_cont (hw : Flux.Test w P) (z : ℝ) :
    Continuous (fun t => accumulated w z t / t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    have hd := (hw.pair_deriv z 0).continuousAt_div
    have h₀ : diffPair w z 0 = 0 := by simp [diffPair]
    have he : accumulated w z 0 = 0 := by simp [accumulated]
    have hu : Function.update (fun x => accumulated w z x / x) 0 0 =
        (fun x => accumulated w z x / x) := by
      apply Function.update_eq_self_iff.mpr
      simp
    simpa only [h₀,he,sub_zero,hu] using hd
  exact (hw.pair_deriv z t).continuousAt.div continuousAt_id ht

theorem band_upper (hw : Flux.Test w P) (hb : 0 < b)
    (h : ∀ t ∈ Ioc (0:ℝ) b, Shell.testedMass w z t ≤ K*t^2) :
    band w b z ≤ 2*K*b := by
  let F := fun t => accumulated w z t / t + K*t
  have hi : IntegrableOn (delta w z) (Icc 0 b) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hw.regular.delta_int z 0 b).1
  have hd (x : ℝ) (hx : x ∈ Ioo 0 b) :
      HasDerivAt F (deriv F x) x ∧ delta w z x ≤ deriv F x := by
    have hp := hx.1
    have he : HasDerivAt (fun t => accumulated w z t/t)
        (delta w z x - accumulated w z x/x^2) x := by
      refine ((hw.pair_deriv z x).fun_div (hasDerivAt_id' x) hp.ne').congr_deriv ?_
      rw [delta,diffPair]
      field_simp
    have hf : HasDerivAt F _ x := he.fun_add ((hasDerivAt_id' x).const_mul K)
    rw [hf.deriv]
    have hu := (div_le_iff₀ (sq_pos_of_pos hp)).mpr
      ((tested_dominates hw.cont z hp.le).trans (h x (Ioo_subset_Ioc_self hx)))
    exact ⟨hf,by linarith only [hu]⟩
  have hc : Continuous F := (avg_cont hw z).add (continuous_const.mul continuous_id)
  have hl := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb.le hc.continuousOn
    (fun x hx => (hd x hx).1.hasDerivWithinAt) hi (fun x hx => (hd x hx).2)
  have hu : accumulated w z b / b ≤ K*b := (div_le_iff₀ hb).mpr (by
    simpa only [sq,mul_assoc] using
      (tested_dominates hw.cont z hb.le).trans (h b (right_mem_Ioc.mpr hb)))
  simp only [F,div_zero,mul_zero,add_zero,sub_zero] at hl
  unfold band
  linarith only [hl,hu]

end DeGregorio.Tube

module
public import DeGregorio.PrincipalRows

/-! # Continuity of the principal value on the open ray -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

theorem response_cont {X H : ℝ → ℝ} (x : Decay X) (hl : UniformLip X)
    (hm : Measurable H) (hi : Integrable H) : Continuous (response X H) := by
  obtain ⟨B,hb,he⟩ := uniform_bound x hl hi
  apply continuous_iff_continuousAt.mpr
  intro t
  refine tendsto_integral_filter_of_dominated_convergence (F := row X H) (f := row X H t)
    B (Eventually.of_forall fun y => (row_int x hl hm hi y).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall fun h => he y h)
    hb (Eventually.of_forall fun h => ?_)
  have hc : Continuous (fun y => row X H y h) := by
    have hx := x.cont
    unfold row
    fun_prop
  exact hc.tendsto t

theorem Correction.principal_cont {m : ℕ} {P n : ℝ → ℝ} (c : Correction m P)
    (a : Admissible (index m) n) (hl : UniformLip (transformed (index m) n)) :
    ContinuousOn (principal m P n) (Ioi 0) := by
  intro r hr
  have hc := response_cont a.value hl c.directed_meas c.directed_int
  have hr' := continuousAt_log (mem_Ioi.mp hr).ne'
  apply ContinuousAt.continuousWithinAt
  have he : ContinuousAt (fun r => exp (-(index m * log r))) r :=
    continuous_exp.continuousAt.comp ((continuousAt_const.mul hr').neg)
  exact he.mul (hc.continuousAt.comp hr')

end DeGregorio.Ray

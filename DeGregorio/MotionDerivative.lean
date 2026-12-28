module
public import DeGregorio.LabelDifference

/-! # Joint differentiability of the characteristic map -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics
open Galerkin

open scoped ContDiff NNReal

def speed (u Y : Field) : Field := fun t b => u t (Y t b)

def timeSlope (u Y : Field) (t : ℝ) (p : Plane) :=
  ∫ r in (0:ℝ)..1, speed u Y (t+r*(p.1-t)) p.2

namespace Motion
variable {u Y : Field} (h : Motion u Y) (hu : Smooth u)
include h hu

theorem speed_cont : Continuous (Function.uncurry (speed u Y)) :=
  (ContDiff.continuous hu).comp (continuous_fst.prodMk h.continuous)

theorem timeSlope_cont (t : ℝ) : Continuous (timeSlope u Y t) := by
  let g := fun p : Plane × ℝ => (t+p.2*(p.1.1-t),p.1.2)
  have c : Continuous g := by unfold g; fun_prop
  exact average_continuous ((h.speed_cont hu).comp c) 0 1

theorem time_increment (p z : Plane) :
    Y z.1 z.2 - Y p.1 z.2 = timeSlope u Y p.1 z * (z.1-p.1) :=
  increment (fun s => h.equation s z.2)
    (show Continuous (fun s => speed u Y s z.2) from
      (h.speed_cont hu).comp (continuous_id.prodMk continuous_const)) p.1 z.1

theorem derivative (p : Plane) :
    HasFDerivAt (Function.uncurry Y) (grad (speed u Y p.1 p.2) (jac u Y p.1 p.2)) p := by
  have e := joint_derivative (Y:=Function.uncurry Y) (B:=fun z => expansion u Y p.2 p.1 z.2)
    p (h.timeSlope_cont hu p.1) ((h.expansion_cont hu p.2 p.1).comp continuous_snd)
    (fun z => by
      rw [← h.time_increment hu,← h.separated hu]
      unfold Function.uncurry
      ring)
  rwa [diagonal,show timeSlope u Y p.1 p = speed u Y p.1 p.2 by simp [timeSlope]] at e

end Motion
end DeGregorio.Characteristics

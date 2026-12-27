module
public import DeGregorio.LabelJets
public import DeGregorio.IntegralParam
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals along a family of particles

Label differentiation under the time integral and interchange of the
two real integrations hold on each compact rectangle.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio
namespace Flow

def trace (X f : Field) : Field := fun t x => f t (X t x)
def primitive (f : Field) : Field := fun t x => ∫ s in (0 : ℝ)..t, f s x

theorem rectangle_swap {a b c d : ℝ} {f : Field}
    (hf : Continuous (Function.uncurry f)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

end Flow

namespace Smooth
open Flow
variable {f X : Field} (hf : Smooth f)
include hf

theorem in_labels (hX : Smooth X) : Smooth (Flow.trace X f) :=
  ContDiff.comp hf (contDiff_fst.prodMk hX)

theorem trace_dx (hX : Smooth X) (t x : ℝ) :
    dx (Flow.trace X f) t x = dx f t (X t x) * dx X t x :=
  ((hf.space_deriv t _).comp x (hX.space_deriv t x)).deriv

theorem trace_dt {w u : Field} {t : ℝ} (h : FlowAt w u X t) (x : ℝ) :
    dt (Flow.trace X f) t x = DeGregorio.material u f t (X t x) :=
  (hf.particle (h.ode_at x)).deriv

theorem time_primitive (t x : ℝ) :
    HasDerivAt (fun s => primitive f s x) (f t x) t := by
  have cf := (hf.time x).continuous
  exact intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt

theorem label_primitive {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (primitive f t) (primitive (dx f) t x) x :=
  differentiate_interval ht (f := fun x s => f s x) (g := fun x s => dx f s x)
    ((ContDiff.continuous hf).comp continuous_swap)
    ((ContDiff.continuous hf.space_smooth).comp continuous_swap)
    (fun y s => hf.space_deriv s y) x

theorem primitive_commute {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    dx (primitive f) t x = primitive (dx f) t x := (hf.label_primitive ht x).deriv

theorem primitive_continuous {t : ℝ} (ht : 0 ≤ t) : Continuous (primitive f t) :=
  continuous_iff_continuousAt.mpr fun x => (hf.label_primitive ht x).continuousAt

theorem primitive_abs_continuous (t : ℝ) : Continuous (primitive (fun v x => |f v x|) t) := by
  have hc : Continuous (fun p : ℝ × ℝ => |f p.2 p.1|) :=
    ((ContDiff.continuous hf).comp continuous_swap).abs
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun x v => |f v x|) hc continuous_const

end Smooth
end DeGregorio

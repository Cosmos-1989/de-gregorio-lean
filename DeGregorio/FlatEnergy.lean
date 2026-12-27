module
public import DeGregorio.LabelPrimitive
public import DeGregorio.FlatAlgebra
public import DeGregorio.MovingInterval

/-!
# The energy and the corrected gradient

All fields are pulled back to labels. The time primitive subtracts
the vorticity term from the evolution of the strain gradient. Its label
derivative is differentiated as an ordinary integral in time.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flat
open Flow

def flux (w X : Field) : Field := fun t x => w t (X t x) * dx w t (X t x)
def theta (w X : Field) : Field := primitive (flux w X)
def density (w u X : Field) : Field := fun t x =>
  dx X t x * (dx (dx u) t (X t x) ^ 2 + dx w t (X t x) ^ 2)
def cost (w u X : Field) : Field := primitive (density w u X)
def ratio (w u X : Field) : Field := fun t x => density w u X t x / dx u t (X t x)
def corrected (w u X : Field) : Field := fun t x => dx (dx u) t (X t x) + theta w X t x
def correctedSlope (w u X : Field) : Field := fun t x =>
  dx X t x * dx (dx (dx u)) t (X t x) + primitive (dx (flux w X)) t x

namespace Window
variable {w u X : Field} {a b T : ℝ} (h : Window w u X a b T)
include h

theorem flux_smooth : Smooth (flux w X) :=
  ContDiff.mul (h.final.hw.in_labels h.final.smooth) (h.final.hw.space_smooth.in_labels h.final.smooth)

theorem density_smooth : Smooth (density w u X) :=
  ContDiff.mul h.final.smooth.space_smooth (ContDiff.add
    (ContDiff.pow (h.final.hu.space_smooth.space_smooth.in_labels h.final.smooth) 2)
    (ContDiff.pow (h.final.hw.space_smooth.in_labels h.final.smooth) 2))

theorem density_nonneg (x : ℝ) : 0 ≤ density w u X T x :=
  mul_nonneg (h.jac_pos x).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem cost_nonneg (x : ℝ) : 0 ≤ cost w u X T x :=
  intervalIntegral.integral_nonneg h.time fun _ ht => (h.restrict ht).density_nonneg x

theorem flux_label (x : ℝ) : dx (flux w X) T x =
    dx X T x * (dx w T (X T x) ^ 2 + w T (X T x) * dx (dx w) T (X T x)) := by
  have cw := h.final.hw
  have cx := h.final.smooth
  have he := (((cw.in_labels cx).space_deriv T x).fun_mul
    ((cw.space_smooth.in_labels cx).space_deriv T x)).deriv
  rw [cw.trace_dx cx, cw.space_smooth.trace_dx cx] at he
  change dx (flux w X) T x = _ at he
  rw [he]
  unfold Flow.trace
  ring

theorem corrected_label (x : ℝ) :
    HasDerivAt (corrected w u X T) (correctedSlope w u X T x) x := by
  have ca := h.final.hu.space_smooth.space_smooth
  have hd := (ca.in_labels h.final.smooth).space_deriv T x
  rw [ca.trace_dx h.final.smooth, mul_comm] at hd
  exact hd.fun_add (h.flux_smooth.label_primitive h.time x)

theorem slope_rate (x : ℝ) :
    HasDerivAt (fun t => correctedSlope w u X t x)
      (dx X T x * ((dx (dx u) T (X T x) ^ 2 + dx w T (X T x) ^ 2) / 2 -
        Pressure.Λ (u T) (w T) (X T x))) T := by
  have hj := h.final.smooth.space_smooth.time_deriv T x
  rw [h.final.jac_rate] at hj
  have hd := h.final.hu.space_smooth.space_smooth.space_smooth.particle (h.final.ode_at x)
  have he := h.flux_smooth.space_smooth.time_primitive T x
  rw [h.flux_label] at he
  rw [h.final.curvature_eq]
  exact ((hj.fun_mul hd).fun_add he).congr_deriv (by ring)

theorem ratio_rate {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivAt (fun t => ratio w u X t x)
      (energyRate (dx X T x) (dx u T (X T x)) (dx (dx u) T (X T x)) (dx w T (X T x))
        (w T (X T x)) (Fourier.mean (w 0)) (Pressure.P (u T) (X T x))
        (deriv (Pressure.P (u T)) (X T x))) T := by
  have hj := h.final.smooth.space_smooth.time_deriv T x
  rw [h.final.jac_rate] at hj
  have da := h.a_rate x
  have db := h.b_rate x
  rw [← h.advect] at da db
  have dq := h.final.strain_deriv x
  rw [h.mean] at dq
  have hq : along X (dx u) x T ≠ 0 :=
    (zero_lt_one.trans_le (h.strain (right_mem_Icc.mpr h.time) hx)).ne'
  have hd := (hj.fun_mul ((da.fun_pow 2).fun_add (db.fun_pow 2))).fun_div dq hq
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  exact hd

end Window
end DeGregorio.Flat

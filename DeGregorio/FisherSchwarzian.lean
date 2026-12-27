module
public import DeGregorio.FlowLevels
public import DeGregorio.JetRates

/-!
# Fisher information and the Schwarzian derivative

Under transport by X, the difference of the two Fisher measures
equals a total derivative minus twice the initial absolute profile
times the Schwarzian of X. The primitive of the total derivative
vanishes at every root.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flow Fisher

namespace Fisher
def boundary (w X : Field) (t a : ℝ) := 2*(|w 0 a| * grad X t a)
def bulk (w X : Field) (t a : ℝ) := -2*(|w 0 a| * schwarz X t a)
def pull (w X : Field) (t a : ℝ) := density (w t) (X t a) * dx X t a

theorem abs_deriv {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) (ha : f a ≠ 0) :
    HasDerivAt (fun t => |f t|) (f a*d/|f a|) a := by
  have he := ((h.fun_pow 2).sqrt (pow_ne_zero _ ha))
  simp only [sqrt_sq_eq_abs,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  refine he.congr_deriv ?_
  have hn := abs_ne_zero.mpr ha
  field_simp

theorem schwarz_identity {v J : ℝ} (hv : v ≠ 0) (hj : 0 < J) (d g H : ℝ) :
    2*(v*d/|v| * g + |v| * H) =
      (d+v*g)^2/|v*J| * J - d^2/|v| - -2*(|v| * (H - g^2/2)) := by
  rw [abs_mul,abs_of_pos hj]
  have hn := abs_ne_zero.mpr hv
  field_simp
  nlinarith only [congrArg (fun t => t*g^2) (sq_abs v)]

end Fisher

namespace RegularFlow
variable {w u X : Field} {T a : ℝ} (h : RegularFlow w u X T)
include h

theorem boundary_rate (ha : w 0 a ≠ 0) :
    HasDerivAt (boundary w X T)
      (pull w X T a - density (w 0) a - bulk w X T a) a := by
  have hd := abs_deriv (h.final.hw.space_deriv 0 a) ha
  refine ((hd.fun_mul (h.grad_deriv a)).const_mul 2).congr_deriv ?_
  change _ = (dx w T (X T a))^2 / |w T (X T a)| * dx X T a -
    (dx w 0 a)^2 / |w 0 a| - -2*(|w 0 a| * (hess X T a-grad X T a^2/2))
  rw [h.transported_slope,h.advect]
  exact schwarz_identity ha (h.jac_pos a) _ _ _

theorem grad_cont : Continuous (grad X T) :=
  continuous_iff_continuousAt.mpr fun a => (h.grad_deriv a).continuousAt

theorem schwarz_cont : Continuous (schwarz X T) := by
  have hg := h.grad_cont
  have hj := h.final.smooth.space_smooth
  have hJ := (hj.space T).continuous
  have h₃ := (hj.space_smooth.space_smooth.space T).continuous
  exact ((h₃.div hJ (fun a => (h.jac_pos a).ne')).sub (hg.pow 2)).sub ((hg.pow 2).div_const 2)

theorem boundary_cont : Continuous (boundary w X T) :=
  (h.profile_initial.1.continuous.abs.mul h.grad_cont).const_mul 2

theorem bulk_cont : Continuous (bulk w X T) :=
  (h.profile_initial.1.continuous.abs.mul h.schwarz_cont).const_mul (-2)

end RegularFlow
end DeGregorio

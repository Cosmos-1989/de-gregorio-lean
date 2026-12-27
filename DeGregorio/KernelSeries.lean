module
public import DeGregorio.OddLattice
public import DeGregorio.RayBound

/-! # The geometric series of the energy kernel on the positive half-line -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Spectral

theorem hyperbolic_ratio {h : ℝ} (hh : 0 < h) :
    exp (-(h/2)) * (exp (-h) / (1-exp (-h))^2 + 1/2 * (1-exp (-h))⁻¹) = Ray.k h := by
  have hp := exp_pos (h/2)
  have hm := one_lt_exp_iff.mpr (half_pos hh)
  have hx : 0 < exp (h/2)^2-1 := by nlinarith
  rw [Ray.k,cosh_eq,sinh_eq,show -h = -(h/2) + -(h/2) by ring,exp_add,exp_neg]
  rw [show 1 - (exp (h/2))⁻¹ * (exp (h/2))⁻¹ = (exp (h/2)^2-1)/exp (h/2)^2 by
    field_simp,
    show exp (h/2) - (exp (h/2))⁻¹ = (exp (h/2)^2-1)/exp (h/2) by field_simp]
  field_simp
  ring

theorem energy_series {h : ℝ} (hh : 0 < h) :
    HasSum (fun n : ℕ => rate n * exp (-rate n * h)) (Ray.k h) := by
  have hm : ‖exp (-h)‖ < 1 := by
    rw [norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
    exact neg_lt_zero.mpr hh
  have hs := ((hasSum_coe_mul_geometric_of_norm_lt_one hm).add
    ((hasSum_geometric_of_norm_lt_one hm).mul_left (1/2))).mul_left (exp (-(h/2)))
  rw [hyperbolic_ratio hh] at hs
  refine hs.congr_fun (fun n => ?_)
  rw [rate,← exp_natCast_mul,show -((n:ℝ)+1/2)*h = -(h/2) + (n:ℝ)*(-h) by ring,exp_add]
  ring

def component (z : ℝ) (n : ℕ) (h : ℝ) :=
  rate n * exp (-rate n * h) * (1 - cos (z*h))

theorem component_nonneg (z : ℝ) (n : ℕ) (h : ℝ) : 0 ≤ component z n h :=
  mul_nonneg (mul_pos (rate_pos n) (exp_pos _)).le (sub_nonneg.mpr (cos_le_one _))

theorem component_sum (z : ℝ) {h : ℝ} (hh : 0 < h) :
    (∑' n, component z n h) = Ray.k h * (1 - cos (z*h)) :=
  ((energy_series hh).mul_right _).tsum_eq

end DeGregorio.Spectral

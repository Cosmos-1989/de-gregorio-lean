module
public import DeGregorio.ThirdJet
public import DeGregorio.TransportRate
public import DeGregorio.Interpolation

/-! # A third-order energy estimate using only the Hilbert transform on L² -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy Fourier

private theorem bound {w q M : ℝ} (hm : 0 < M) (hw : |w| ≤ M) (hq : |q| ≤ M)
    (a b p : ℝ) :
    |2*a*(w*b+2*p-2*q*a)+q*a^2| ≤ M*(29*a^2+b^2) + 4/(25*M)*p^2 := by
  have d := mul_nonneg (sub_nonneg.mpr (sq_le_sq.mpr (hw.trans (le_abs_self M)))) (sq_nonneg a)
  rw [abs_le]
  constructor
  · have h := mul_nonneg (show 0 ≤ M-q by linarith [(abs_le.mp hq).2]) (sq_nonneg a)
    field_simp
    linarith only [d, mul_nonneg hm.le h, sq_nonneg (w*a + M*b),
      sq_nonneg (25*M*a+2*p)]
  · have h := mul_nonneg (show 0 ≤ M+q by linarith [(abs_le.mp hq).1]) (sq_nonneg a)
    field_simp
    linarith only [d, mul_nonneg hm.le h, sq_nonneg (w*a - M*b),
      sq_nonneg (25*M*a-2*p)]

theorem top {u w : ℝ → ℝ} {M : ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hh : Hilbert w (deriv u)) (hm : 0 < M)
    (hv : ∀ r ∈ Icc 0 (2*π), |w r| ≤ M) (hq : ∀ r ∈ Icc 0 (2*π), |deriv u r| ≤ M) :
    |rate (third w) (third (rhs u w))| ≤ 62*M*mass (third w) := by
  have hw₃ := hw.derivative.derivative.derivative
  have hu₃ := hu.derivative.derivative.derivative
  have c := (rhs_smooth hu hw).derivative.derivative.derivative.1.continuous
  have a : Continuous (third w) := hw₃.1.continuous
  have b : Continuous (third (deriv u)) := hu₃.derivative.1.continuous
  have p : Continuous (fun x => deriv w x * third u x) := product_cont hw hu.derivative
  have e := transport hu hw₃ c
    (F:=fun x => M*(29*third w x^2 + third (deriv u) x^2) +
      4/(25*M)*(deriv w x * third u x)^2) (by fun_prop) (by
        intro x hx
        change |2 * third w x * (third (rhs u w) x + u x * deriv (third w) x) +
          deriv u x * third w x^2| ≤ _
        rw [third_rhs hu hw x, mul_assoc (2:ℝ) (deriv w x)]
        exact bound hm (hv x hx) (hq x hx) _ _ _)
  have power {f : ℝ → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun x => f x^2) volume 0 (2*π) :=
    (hf.pow 2).intervalIntegrable _ _
  have ia := (power a).const_mul 29
  have ib := power b
  have ip := (power p).const_mul (4/(25*M))
  rw [intervalIntegral.integral_add ((ia.add ib).const_mul M) ip,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add ia ib,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e
  have hb := hilbert a b (third_hilbert hw hu.derivative hh)
  have hp := interpolate hm hw hu.derivative hv hq
  change mass (fun x => deriv w x * third u x) ≤
    100*M^2*(mass (third w)+mass (third (deriv u))) at hp
  refine e.trans ?_
  change M*(29*mass (third w) + mass (third (deriv u))) +
    4/(25*M)*mass (fun x => deriv w x * third u x) ≤ _
  field_simp
  linarith only [hp, mul_le_mul_of_nonneg_left hb (sq_nonneg M)]

end DeGregorio.Sobolev

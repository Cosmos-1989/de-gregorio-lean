module
public import DeGregorio.PressureMass

/-!
# Pressure, trace, and the signed primitive on the lift
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio.Trace

theorem pressure_trace (u w : ℝ → ℝ) (x : ℝ)
    (cu : ContDiff ℝ ∞ u) (pu : Function.Periodic u (2*π))
    (cw : ContDiff ℝ ∞ w) (pw : Function.Periodic w (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv u y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w y : ℂ)) n) :
    let U := fun n : ℕ => AddCircle.fourierCoeffOn two_pi_pos (fun y => (u y : ℂ)) n
    let m := (AddCircle.fourierCoeffOn two_pi_pos (fun y => (w y : ℂ)) 0).re
    let T := fun k : ℕ => ∑' n : ℕ, if k < n then
      U n * AddCircle.fourier n (x : AddCircle (2*π)) else 0
    let p := fun k : ℕ => 2*(2*(k:ℝ)+1)*‖T k‖^2
    let P := ∑' k, p k
    let F := fun t : ℝ => 2*Complex.I * ∑' k : ℕ, T k *
      ∫ z in (k:ℝ)..(k:ℝ)+1, Complex.exp (((z*t:ℝ):ℂ)*Complex.I)
    Summable p ∧ Summable (fun k => ‖T k‖) ∧ Continuous F ∧
    F 0 = ((deriv u x:ℝ):ℂ) + ((m-w x:ℝ):ℂ)*Complex.I ∧
    (∀ t : ℝ, (t:ℂ)*F t = ((u (x+t)-u x:ℝ):ℂ) +
      ((m*t - ∫ v in (0:ℝ)..t, w (x+v):ℝ):ℂ)*Complex.I) ∧
    (∀ a ℓ : ℝ, 0 < ℓ →
      ‖∫ t in a..a+ℓ, F t‖^2 ≤ 2*P*(ℓ^2*(1+2*log (1+2/ℓ)))) ∧
    (∀ R : ℝ, 0 < R → (∀ y, |w y| ≤ |y-x| * R) → ∀ s,
      |∫ t in (0:ℝ)..s, w (x+t)| ≤ |s| * (|m| + 2 + √(2*P*(1+2*log (1+2*R))))) := by
  intro U m T p P F
  have hu : SmoothDatum u := ⟨cu,pu⟩
  have hw : SmoothDatum w := ⟨cw,pw⟩
  have he : HasSum p (Pressure.P u x) := pressure_sum hu x
  have hp : P = Pressure.P u x := he.tsum_eq
  rw [hp]
  exact ⟨he.summable,tails hu x,trace_cont hu x,trace_origin hu hw hh x,
    trace_diff hu hw hh x,fun a _ hl => trace_average hu x a hl,
    fun _ hr hb => signed_mass hu hw hh hr hb⟩

end DeGregorio.Trace

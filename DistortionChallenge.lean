module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Pressure traces, mass near a zero and distortion -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical
namespace DeGregorio.Ray

def k (h : ℝ) := cosh (h/2) / (4 * sinh (h/2)^2)

def D (F : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ∫⁻ v : ℝ, ENNReal.ofReal ((F t - F v)^2 * k (t-v))

def profile (α : ℝ) (n : ℝ → ℝ) (t : ℝ) :=
  (∫ b in (0 : ℝ)..exp t, n b) / (exp t)^α

end DeGregorio.Ray

namespace DeGregorio.Trace

/-- Sections 2 and 8, pressure trace and primitive. -/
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
      |∫ t in (0:ℝ)..s, w (x+t)| ≤ |s| * (|m| + 2 + √(2*P*(1+2*log (1+2*R))))) := by sorry

end DeGregorio.Trace

namespace DeGregorio.Window

/-- Section 8, control by the ray dissipation. -/
theorem primitive_growth (f : ℝ → ℝ) (hf : Continuous f) {P R : ℝ}
    (hp : ∀ r, |f r| ≤ P) (hr : 0 ≤ R) (hb : ∀ r, 0 ≤ r → |f r| ≤ R*r)
    {y : ℝ} (hy : 0 < y) :
    let F := Ray.profile (3/2) f
    Ray.D F ≠ ⊤ ∧
    |∫ r in (0:ℝ)..y, f r| ≤
      (4 + 3*exp 1*(1+2*log (1+R*√y))*√(Ray.D F).toReal) * (y*√y) := by sorry

end DeGregorio.Window

namespace DeGregorio.Pieces

/-- Section 8, passage from signed to absolute primitives. -/
theorem absolute_mass {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {y M E : ℝ}
    (hf : Continuous f) (hy : 0 ≤ y) (he : 0 ≤ E)
    (hp : ∀ s ∈ Icc 0 y, |∫ r in (0:ℝ)..s, f r| ≤ M)
    (a b : ι → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ y ∧
      ((∀ t ∈ Ioo (a i) (b i), 0 ≤ f t) ∨ (∀ t ∈ Ioo (a i) (b i), f t ≤ 0)))
    (cover : ∀ t ∈ Ioo 0 y, |f t| ≤ E ∨ ∃ i, t ∈ Ioo (a i) (b i)) :
    (∫ t in (0:ℝ)..y, |f t|) ≤ y*E + (Fintype.card ι:ℝ)*(2*M) := by sorry

end DeGregorio.Pieces

namespace DeGregorio.Pieces

/-- Section 8, two absolute mass estimates near a zero. -/
theorem two_masses {ι : Type*} [Fintype ι] (u w : ℝ → ℝ) (x : ℝ)
    (cu : ContDiff ℝ ∞ u) (pu : Function.Periodic u (2*π))
    (cw : ContDiff ℝ ∞ w) (pw : Function.Periodic w (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv u y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w y : ℂ)) n)
    {R U ε y : ℝ} (hr : 0 < R) (hb : ∀ s, |w s| ≤ |s-x| * R)
    (he : |ε| = 1) (hy : 0 < y) (hu : 0 ≤ U) (a b : ι → ℝ) :
    let m := (AddCircle.fourierCoeffOn two_pi_pos (fun s => (w s : ℂ)) 0).re
    let T := fun k : ℕ => ∑' n : ℕ, if k < n then
      AddCircle.fourierCoeffOn two_pi_pos (fun s => (u s : ℂ)) n *
        AddCircle.fourier n (x : AddCircle (2*π)) else 0
    let P := ∑' k : ℕ, 2*(2*(k:ℝ)+1)*‖T k‖^2
    let f := fun r => ε*w (x+ε*r)
    let D := Ray.D (Ray.profile (3/2) f)
    let N : ℝ := Fintype.card ι
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ y ∧
      ((∀ t ∈ Ioo (a i) (b i), 0 ≤ f t) ∨ (∀ t ∈ Ioo (a i) (b i), f t ≤ 0))) →
    (∀ t ∈ Ioo 0 y, |f t| ≤ U ∨ ∃ i, t ∈ Ioo (a i) (b i)) →
    D ≠ ⊤ ∧
    (∫ t in (0:ℝ)..y, |f t|) ≤ min
      ((√(U*R) + 2*N*(4 + 3*exp 1*(1+2*log (1+R*√y))*√D.toReal)) * (y*√y))
      ((U + 2*N*(|m| + 2 + √(2*P*(1+2*log (1+2*R))))) * y) := by sorry

end DeGregorio.Pieces

namespace DeGregorio.StrainTime

/-- Section 8, averaging at the strain time scale. -/
theorem weighted_averaging {T m R : ℝ} {Q P V : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ Q t) (hr : ∀ t ∈ Icc 0 T, Q t ≤ R)
    (hp : ContinuousOn P (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2+m^2)/2-P t) t)
    (hv : ContinuousOn V (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, 0 ≤ V t) :
    let H := fun s => 1 + ∫ v in (0:ℝ)..s, V v / ((Q s)⁻¹ + (s-v))
    ContinuousOn H (Icc 0 T) ∧
    (∀ s ∈ Icc 0 T, 1 ≤ H s ∧ ∀ l, (Q s)⁻¹ ≤ l →
      (∫ v in max 0 (s-l)..s, V v)/l ≤ 2*(H s - 1)) ∧
    (∫ s in (0:ℝ)..T, (1+P s)/Q s) ≤ log (Q 0)+(2+m^2)*T+(∫ s in (0:ℝ)..T, Q s) ∧
    (∫ s in (0:ℝ)..T, (1+P s)/Q s^2) ≤ 1+(2+m^2)*T ∧
    (∫ s in (0:ℝ)..T, (1+P s)/Q s^2 * H s) ≤
      1+(2+m^2)*T+(log (1+T)+log R+(2+m^2)*T)*(∫ v in (0:ℝ)..T, V v) := by sorry

end DeGregorio.StrainTime

namespace DeGregorio.StrainTime

/-- Section 8, integrated pressure cost for both radii. -/
theorem radius_payment {T m R X C : ℝ} {Q P V : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ Q t) (hr : ∀ t ∈ Icc 0 T, Q t ≤ R)
    (hp : ContinuousOn P (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2+m^2)/2-P t) t)
    (hv : ContinuousOn V (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hx : 1 ≤ X) (hc : 1 ≤ C)
    (h₀ : Q 0 + (2+m^2)*T ≤ C) (hl : log (1+T) + log R + (2+m^2)*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (hs : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108)
    (hi : (∫ s in (0:ℝ)..T, V s) ≤ C*X^144) :
    let H := fun s => 1 + ∫ v in (0:ℝ)..s, V v / ((Q s)⁻¹ + (s-v))
    let N := fun s => 1 + X^162/(Q s)^2 + X^30*H s/(Q s)^2 + X^120/Q s
    ContinuousOn N (Icc 0 T) ∧
    (∀ s ∈ Icc 0 T, 1 ≤ N s ∧ X^162 ≤ N s*Q s^2 ∧
      H s ≤ N s*Q s^2 ∧ X^270*H s ≤ N s^3*Q s^4) ∧
    (∫ s in (0:ℝ)..T, (1 + P s)*(X^135/Q s)) ≤ 2*C*X^189 ∧
    (∫ s in (0:ℝ)..T, (1 + P s)*N s) ≤ (6*C+C^2)*X^174 := by sorry

end DeGregorio.StrainTime

namespace DeGregorio.StrainTime

/-- Section 8, time integration of both interaction estimates. -/
theorem two_gains {T m R X C K : ℝ} {Q P V A F D : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ Q t) (hr : ∀ t ∈ Icc 0 T, Q t ≤ R)
    (hp : ContinuousOn P (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (he : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2+m^2)/2-P t) t)
    (hv : ContinuousOn V (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hk : 0 ≤ K)
    (h₀ : Q 0 + (2+m^2)*T ≤ C) (hl : log (1+T) + log R + (2+m^2)*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (hs : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108)
    (ia : IntervalIntegrable A volume 0 T) (if' : IntervalIntegrable F volume 0 T)
    (id' : IntervalIntegrable D volume 0 T)
    (hf : (∫ t in (0:ℝ)..T, F t) ≤ C*X^54)
    (hd : (∫ t in (0:ℝ)..T, D t) ≤ C*X^54) :
    let H := fun s => 1 + ∫ v in (0:ℝ)..s, V v / ((Q s)⁻¹ + (s-v))
    let N := fun s => 1 + X^162/(Q s)^2 + X^30*H s/(Q s)^2 + X^120/Q s
    let split := fun B : ℝ → ℝ => ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b →
      A t ≤ K*(F t + (1+P t)*B t / b + b^2*D t)
    (split (fun t => X^135/Q t) → (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+2*C)*X^144) ∧
    ((∫ s in (0:ℝ)..T, V s) ≤ C*X^144 → split N →
      (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+(6*C+C^2))*X^134) := by sorry

end DeGregorio.StrainTime

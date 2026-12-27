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

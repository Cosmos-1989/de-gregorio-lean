module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Signed moments on the two rays -/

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

namespace DeGregorio.Moment

/-- Section 7, the signed finite part. -/
theorem signed_limit {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (z : ℝ) :
    (∀ a : ℝ, 0 < a → IntegrableOn (fun x => Real.sign x * f (z+x) / x^2) {x | a < |x|}) ∧
    ∃ B : ℝ, Tendsto (fun a => (∫ x in {x | a < |x|}, Real.sign x * f (z+x) / x^2)
      - 2 * deriv f z * log (1/a)) (𝓝[>] 0) (𝓝 B) := by sorry

end DeGregorio.Moment

namespace DeGregorio.Moment

/-- Lemma 7.1, the material moment identity. -/
theorem moment_identity (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    (h₀ : ∀ x, X 0 x = x) (hc : w 0 c = 0)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n) :
    let b := fun t => X t c
    let B := fun t => limUnder (𝓝[>] (0:ℝ)) (fun a =>
      (∫ x in {x | a < |x|}, Real.sign x * w t (b t+x) / x^2)
        - 2 * deriv (w t) (b t) * log (1/a))
    let j := fun t x => Real.sign x * w t (b t+x) / x^2 *
      (deriv (u t) (b t+x) - (u t (b t+x)-u t (b t))/x)
    ∀ t ∈ Icc 0 T, Integrable (j t) ∧ HasDerivAt B
      (2 * deriv (w t) (b t) * deriv (u t) (b t) + 2 * ∫ x, j t x) t := by sorry

end DeGregorio.Moment

namespace DeGregorio.Moment

/-- Section 7, the unbounded periodic ray. -/
theorem periodic_ray_pv (n : ℝ → ℝ) {P : ℝ} (hn : Continuous n)
    (hp : Function.Periodic n (2*π)) (hz : n 0 = 0)
    (hb : ∀ x, |n x| ≤ P) (hl : ∀ x y : ℝ, |n x - n y| ≤ P * |x-y|) :
    let F := Ray.profile (3/2) n
    let K := fun r s : ℝ => -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))
    let U := fun r a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    Integrable (fun t => F t^2) ∧ Integrable (fun t => deriv F t ^ 2) ∧ Ray.D F ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => n s * K r s) (U r a)) ∧
        Tendsto (fun a => ∫ s in U r a, n s * K r s) (𝓝[>] 0) (𝓝 (g r))) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -(Ray.D F).toReal := by sorry

end DeGregorio.Moment

namespace DeGregorio.Moment

/-- Lemma 7.1, decomposition of the moment source. -/
theorem moment_expansion {w u : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u)
    (pw : Function.Periodic w (2*π)) (pu : Function.Periodic u (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv u x : ℝ) : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w x : ℂ)) k)
    {z : ℝ} (hz : w z = 0) :
    let n := fun r => w (z+r)
    let g := fun s => -w (z-s)
    let F := Ray.profile (3/2) n
    let G := Ray.profile (3/2) g
    let K := fun r s : ℝ => (log (1 + r/s) - r/(r+s)) / r^3
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let j := fun x => Real.sign x * w (z+x) / x^2 * (deriv u (z+x) - (u (z+x)-u z)/x)
    Ray.D F ≠ ⊤ ∧ Ray.D G ≠ ⊤ ∧ Integrable j ∧
    Integrable (fun p : ℝ × ℝ => n p.1 * g p.2 / (p.1+p.2)^3) μ ∧
    Integrable (fun p : ℝ × ℝ => n p.1 * g p.2 * K p.1 p.2) μ ∧
    Integrable (fun p : ℝ × ℝ => g p.1 * n p.2 * K p.1 p.2) μ ∧
    π * (2 * ∫ x, j x) = (Ray.D F).toReal + (Ray.D G).toReal +
      2 * ((∫ p : ℝ × ℝ, n p.1 * g p.2 * K p.1 p.2 ∂μ) +
           (∫ p : ℝ × ℝ, g p.1 * n p.2 * K p.1 p.2 ∂μ)) := by sorry

end DeGregorio.Moment

namespace DeGregorio.Mixed

/-- Section 7, signed interaction transferred to logarithmic derivatives. -/
theorem signed_identity (f g : ℝ → ℝ) {P Q : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ P) (bg : ∀ x, |g x| ≤ Q)
    (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) (lg : ∀ x, 0 ≤ x → |g x| ≤ Q*x) :
    let F := Ray.profile (3/2) f
    let G := Ray.profile (3/2) g
    let K := fun r s : ℝ => (log (1+r/s)-r/(r+s))/r^3
    let W := fun r s : ℝ => √(r*s)/(r+s)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let J := fun r s => 8/(r+s)^3 - 2*(3/4)*(K r s + K s r)
    let H := fun x y => 8*W (exp x) (exp y)^3 + 6*W (exp x) (exp y)
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * J z.1 z.2) μ ∧
    Integrable (fun z : ℝ × ℝ => deriv F z.1 * deriv G z.2 * H z.1 z.2) ν ∧
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * J z.1 z.2 ∂μ) =
      ∫ z : ℝ × ℝ, deriv F z.1 * deriv G z.2 * H z.1 z.2 ∂ν := by sorry

end DeGregorio.Mixed

namespace DeGregorio.Mixed

/-- Section 10, comparison on two separated profiles. -/
theorem shifted_bound (f g : ℝ → ℝ) {P Q : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ P) (bg : ∀ x, |g x| ≤ Q)
    (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) (lg : ∀ x, 0 ≤ x → |g x| ≤ Q*x)
    (nf : ∀ x, 0 < x → 0 ≤ f x) (ng : ∀ x, 0 < x → 0 ≤ g x) {h : ℝ} (hh : 0 ≤ h) :
    let F := Ray.profile (3/2) f
    let G := Ray.profile (3/2) g
    let K := fun r s : ℝ => (log (1+r/s)-r/(r+s))/r^3
    let W := fun r s : ℝ => √(r*s)/(r+s+h)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let J := fun r s => 8/(r+s+h)^3 - 2*(99/100)*(K r (s+h) + K s (r+h))
    let H := fun x y => 8*W (exp x) (exp y)^3 + (9-4*(99/100))*W (exp x) (exp y)
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * J z.1 z.2) μ ∧
    Integrable (fun z : ℝ × ℝ => deriv F z.1 * deriv G z.2 * H z.1 z.2) ν ∧
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * J z.1 z.2 ∂μ) ≤
      ∫ z : ℝ × ℝ, deriv F z.1 * deriv G z.2 * H z.1 z.2 ∂ν := by sorry

end DeGregorio.Mixed

namespace DeGregorio.Mixed

/-- Section 10, the off-diagonal integral estimate. -/
theorem absolute_cost (f g : ℝ → ℝ) {P Q : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ P) (bg : ∀ x, |g x| ≤ Q)
    (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) (lg : ∀ x, 0 ≤ x → |g x| ≤ Q*x)
    (nf : ∀ x, 0 < x → 0 ≤ f x) (ng : ∀ x, 0 < x → 0 ≤ g x) {h : ℝ} (hh : 0 ≤ h) :
    let F := Ray.profile (3/2) f
    let G := Ray.profile (3/2) g
    let A := fun (v : ℝ → ℝ) (k ξ : ℝ) =>
      ∫ t, deriv v t * ((ξ * exp t) ^ (k/2) * exp (-(ξ * exp t)))
    let C := fun k => ∫ ξ in Ioi (0:ℝ),
      exp (-ξ*h) * |A F k ξ| * |A G k ξ| / (Real.Gamma k * ξ)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 / (z.1*z.2*(z.1+z.2+h))) μ ∧
    8*C 3 + (9-4*(99/100))*C 1 ≤
      44 * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f r * g s / (r*s*(r+s+h)) := by sorry

end DeGregorio.Mixed

namespace DeGregorio.Spectral

/-- Section 7, the dissipation multiplier. -/
theorem ray_spectrum (f : ℝ → ℝ) {P : ℝ} (hf : Continuous f)
    (bf : ∀ x, |f x| ≤ P) (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) :
    let F := Ray.profile (3/2) f
    let A := fun ξ : ℝ => ∫ t : ℝ,
      Complex.exp (((2*π*(-ξ)*t:ℝ):ℂ)*Complex.I) * (F t:ℂ)
    let E := fun ξ : ℝ => (2*π*(2*π*ξ)*Real.tanh (π*(2*π*ξ))) * ‖A ξ‖^2
    Ray.D F ≠ ⊤ ∧ Integrable E ∧ (Ray.D F).toReal = ∫ ξ, E ξ := by sorry

end DeGregorio.Spectral

namespace DeGregorio.Moment

/-- Lemma 7.1, strict inequality at each zero. -/
theorem strict_moment {w u : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u)
    (pw : Function.Periodic w (2*π)) (pu : Function.Periodic u (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv u x : ℝ) : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w x : ℂ)) k)
    {z : ℝ} (hz : w z = 0) :
    let n := fun r => w (z+r)
    let g := fun s => -w (z-s)
    let F := Ray.profile (3/2) n
    let G := Ray.profile (3/2) g
    let I := 8/π * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), n r * g s / (r+s)^3
    let J := 2 * ∫ x, Real.sign x * w (z+x) / x^2 * (deriv u (z+x) - (u (z+x)-u z)/x)
    let gap := 1/π * (3/4 - 7/(4*π))
    0 < gap ∧ Ray.D F ≠ ⊤ ∧ Ray.D G ≠ ⊤ ∧
    I - 3/4 * J ≤ -gap * ((Ray.D F).toReal + (Ray.D G).toReal) := by sorry

end DeGregorio.Moment

namespace DeGregorio.Spectral

/-- Section 10, the half diagonal. -/
theorem diagonal_estimate (f : ℝ → ℝ) {P : ℝ} (hf : Continuous f)
    (bf : ∀ x, |f x| ≤ P) (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) :
    let F := Ray.profile (3/2) f
    let H := fun t : ℝ => (1 / cosh (t/2))^3 + ((9-4*(99/100))/2) / cosh (t/2)
    let Q := fun z : ℝ × ℝ => deriv F z.1 * deriv F z.2 * H (z.2-z.1)
    Ray.D F ≠ ⊤ ∧ Integrable Q (volume.prod volume) ∧
    (∫ z, Q z ∂volume.prod volume) / 2 ≤ 151 / (100*π) * (Ray.D F).toReal := by sorry

end DeGregorio.Spectral

namespace DeGregorio.Scale

/-- Lemma 10.1, simultaneous mixed comparison with quantitative mass and separation hypotheses. -/
theorem mixed_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (f g : ι → ℝ → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (2*π)) {R B A τ a T : ℝ}
    (ht : 0 < τ) (hu : τ ≤ 1) (ha : 0 < a) (haT : a ≤ T) :
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let d := fun i j => min |x i-x j| (2*π-|x i-x j|)
    let h := fun i j => if x i ≤ x j then x j-x i else 2*π+x j-x i
    let K := fun r s : ℝ => (log (1+r/s)-r/(r+s))/r^3
    let J := fun b r s => 8/(r+s+b)^3 - 2*(99/100)*(K r (s+b) + K s (r+b))
    let valid := fun (v : ι → ℝ → ℝ) =>
      (∀ i, Continuous (v i) ∧ (∀ r, 0 < r → 0 ≤ v i r) ∧ (∀ r, T < r → v i r = 0) ∧
        (∃ P : ℝ, ∀ r, 0 ≤ r → |v i r| ≤ P*r) ∧
        ∀ r ∈ Ioc 0 T, (∫ t in (0:ℝ)..r, v i t) ≤ min (R*r^2) (B*r*√r)) ∧
      ∀ i j, i ≠ j → (∫ p : ℝ × ℝ, v i p.1 * v j p.2 / (p.1+p.2+d i j)^3 ∂μ) ≤ A
    let D := fun (v : ι → ℝ → ℝ) => ∑ i, (Ray.D (Ray.profile (3/2) (v i))).toReal
    let C := ∑ i, ∑ j, if h i j < 1 then
      ∫ p : ℝ × ℝ, f i p.1 * g j p.2 * J (h i j) p.1 p.2 ∂μ else 0
    let N : ℝ := Fintype.card ι
    valid f → valid g →
    (∀ i, Ray.D (Ray.profile (3/2) (f i)) ≠ ⊤ ∧ Ray.D (Ray.profile (3/2) (g i)) ≠ ⊤) ∧
    (∀ i j, Integrable (fun p : ℝ × ℝ => f i p.1 * g j p.2 * J (h i j) p.1 p.2) μ) ∧
    C ≤ 151/(100*π) * (D f + D g) + 44*N*(N-1) *
      (4/τ^2*A + 2*(4*R^2*τ*a + 3*B^2*√τ*(1+3/2*log (T/a)))) := by sorry

end DeGregorio.Scale

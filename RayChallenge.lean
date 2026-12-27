module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Nonnegative quadratic forms in logarithmic coordinates

The dissipation may take the value infinity until its finiteness
has been proved. A zero outer weight contributes zero even then.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace DeGregorio.Ray

def k (h : ℝ) := cosh (h/2) / (4 * sinh (h/2)^2)

def D (F : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, ∫⁻ v : ℝ, ENNReal.ofReal ((F t - F v)^2 * k (t-v))

def profile (α : ℝ) (n : ℝ → ℝ) (t : ℝ) :=
  (∫ b in (0 : ℝ)..exp t, n b) / (exp t)^α

def incoming (v : ℝ → ℝ) (y : ℝ) :=
  profile (5/2) (fun b => max (v (y-b)) 0)

def outgoing (v : ℝ → ℝ) (x : ℝ) :=
  profile (5/2) (fun b => max (-v (x+b)) 0)

def dissipation (v : ℝ → ℝ) : ℝ≥0∞ :=
  (∫⁻ y in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (-v y) 0) * D (incoming v y)) +
  (∫⁻ x in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (v x) 0) * D (outgoing v x))

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, exact row of the truncated logarithmic kernel. -/
theorem physical_row {r : ℝ} (hr : 0 < r) :
    let B := fun a => (∫ v in {v : ℝ | a < |r-exp v|}, k (log r - v)) - 2*r/a
    (∀ a : ℝ, 0 < a → IntegrableOn (fun v => k (log r - v)) {v | a < |r-exp v|} ∧
      B a = √(r*(r-a))/a + √(r*(r+a))/a - 2*r/a ∧ |B a| ≤ 2*min 1 (a/r)) ∧
    Tendsto B (𝓝[>] 0) (𝓝 0) := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, diagonal subtraction and polarization. -/
theorem ray_finite_part (F : ℝ → ℝ) (hf : Measurable F)
    (hi : Integrable (fun t => F t^2)) (hw : Integrable (fun t => exp t * F t^2))
    (hd : D F ≠ ⊤) :
    let B := fun a (z : ℝ × ℝ) => 2 * F z.1 * F z.2 *
      (if a < |exp z.1 - exp z.2| then k (z.1-z.2) else 0)
    let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
    (∀ a : ℝ, 0 < a → Integrable (B a) μ) ∧
      Tendsto (fun a => (∫ z, B a z ∂μ) - 4/a * ∫ t, exp t * F t^2)
        (𝓝[>] 0) (𝓝 (-(D F).toReal)) := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, continuity estimate for the logarithmic energy. -/
theorem sobolev_control (F G : ℝ → ℝ) (hi : Integrable (fun x => F x ^ 2))
    (hg : Continuous G) (hj : Integrable (fun x => G x ^ 2))
    (hd : ∀ x, HasDerivAt F (G x) x) :
    D F ≠ ⊤ ∧ (D F).toReal ≤ 2 * cosh 1 * (∫ x, G x^2) +
      8 * (2 * sinh (1/2))⁻¹ * (∫ x, F x^2) := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, finiteness for compact one-sided densities. -/
theorem one_sided_profile (n : ℝ → ℝ) {R M : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (hb : ∀ x, 0 ≤ x → |n x| ≤ M*x) :
    let F := profile (3/2) n
    Integrable (fun t => F t^2) ∧ Integrable (fun t => deriv F t ^ 2) ∧ D F ≠ ⊤ := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 5, finiteness at every point of positive outer weight. -/
theorem both_profiles (v : ℝ → ℝ) (hv : Continuous v) (hp : Function.Periodic v (2*π)) :
    (∀ y, v y < 0 → D (incoming v y) ≠ ⊤) ∧
    (∀ x, 0 < v x → D (outgoing v x) ≠ ⊤) := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Lemma 5.1, coercive mass bound. -/
theorem cubic_mass (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ → ℝ, Continuous v → Function.Periodic v (2*π) →
      |(1/(2*π)) * (∫ x in (0 : ℝ)..2*π, v x)| ≤ M → dissipation v ≠ ⊤ →
      (1 + (∫ x in (0 : ℝ)..2*π, |v x|))^3 ≤ C * (1+(dissipation v).toReal) := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, symmetric one-sided quadratic identity. -/
theorem one_quadratic (n : ℝ → ℝ) {R M : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (hb : ∀ x, 0 ≤ x → |n x| ≤ M*x) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let W := fun z : ℝ × ℝ =>
      let r := z.1
      let s := z.2
      n r * n s * ((r+s)/(r^2*s^2) + log (|r-s|/s)/r^3 + log (|r-s|/r)/s^3)
    D (profile (3/2) n) ≠ ⊤ ∧ Integrable W μ ∧
      (∫ z, W z ∂μ) = -(D (profile (3/2) n)).toReal := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 5, symmetric ordered quadratic identity. -/
theorem pair_quadratic (n : ℝ → ℝ) {d M : ℝ} (hn : Continuous n)
    (hd : 0 < d) (hz : ∀ x ∈ Icc 0 d, n x = 0) (hb : ∀ x, |n x| ≤ M) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let W := fun z : ℝ × ℝ =>
      let r := z.1
      let s := z.2
      n r * n s * ((1/r^4-1/s^4)/(s-r) + 1/r^4/s + 1/s^4/r -
        2/r^5 * log (s/|r-s|) - 2/s^5 * log (r/|r-s|))
    D (profile (5/2) n) ≠ ⊤ ∧ Integrable W μ ∧
      (∫ z, W z ∂μ) = -2 * (D (profile (5/2) n)).toReal := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, principal value of the one-sided density. -/
theorem one_pv (n : ℝ → ℝ) {R L : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (h₀ : n 0 = 0)
    (hL : 0 ≤ L) (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|) :
    let K := fun r s : ℝ => -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))
    let U := fun r a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    D (profile (3/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => n s * K r s) (U r a)) ∧
        Tendsto (fun a => ∫ s in U r a, n s * K r s) (𝓝[>] 0) (𝓝 (g r))) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -(D (profile (3/2) n)).toReal := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 5, two positive factors at fixed outer point. -/
theorem pair_pv (n : ℝ → ℝ) {d M L : ℝ} (hn : Continuous n)
    (hd : 0 < d) (hz : ∀ x ∈ Icc 0 d, n x = 0) (hb : ∀ x, |n x| ≤ M)
    (hL : 0 ≤ L) (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|) :
    let K := fun r s : ℝ => 1/r^4 * (1/(s-r) + 1/s - 2/r * log (s/|r-s|))
    let U := fun r a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    D (profile (5/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => n s * K r s) (U r a)) ∧
        Tendsto (fun a => ∫ s in U r a, n s * K r s) (𝓝[>] 0) (𝓝 (g r))) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -2 * (D (profile (5/2) n)).toReal := by sorry

end DeGregorio.Ray

namespace DeGregorio.Ray

/-- Section 4, one-sided Hilbert identity. -/
theorem one_sided_identity (n : ℝ → ℝ) {R L : ℝ} (hn : Continuous n)
    (hR : 0 < R) (h₀ : ∀ x : ℝ, x ≤ 0 → n x = 0) (hz : ∀ x : ℝ, R ≤ x → n x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y : ℝ, |n x - n y| ≤ L * |x-y|) :
    let U := fun x a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-x|}
    let W := fun (g : ℝ → ℝ) (x : ℝ) =>
      n x / x^2 * (g x - (∫ b in (0:ℝ)..x, g b) / x)
    D (profile (3/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ x : ℝ,
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => -n s / (π*(x-s))) (U x a)) ∧
        Tendsto (fun a => ∫ s in U x a, -n s / (π*(x-s))) (𝓝[>] 0) (𝓝 (g x))) ∧
      IntegrableOn (W g) (Ioi 0) ∧
      2 * π * (∫ x in Ioi (0:ℝ), W g x) = -(D (profile (3/2) n)).toReal := by sorry

end DeGregorio.Ray

namespace DeGregorio.Flux

/-- Lemma 5.1, the sign and finiteness of the interior term. -/
theorem interior_dissipation (f Q : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hc : Continuous Q) (hq : Function.Periodic Q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (Q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k) :
    let W := fun x r : ℝ =>
      (Q x + Q (x+r) - 2/r * (∫ b in x..x+r, Q b)) *
        (max (f x) 0 * max (-f (x+r)) 0) / r^4
    Ray.dissipation f ≠ ⊤ ∧
    Integrable (Function.uncurry W)
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), W x r) + π⁻¹ * (Ray.dissipation f).toReal ≤ 0 := by sorry

end DeGregorio.Flux

namespace DeGregorio.Flux

/-- Lemma 5.1, differential inequality including the independent source. -/
theorem ordered_dissipation (v u w : ℝ → ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pv : ∀ τ, Function.Periodic (v τ) (2*π)) (pu : ∀ τ, Function.Periodic (u τ) (2*π))
    (hd : ∀ τ ∈ Icc s t, ∀ x, deriv (fun z => v z x) τ + u τ x * deriv (v τ) x =
      deriv (u τ) x * v τ x) (hw : ∀ τ ∈ Ioo s t, Continuous (w τ))
    (hq : ∀ τ ∈ Ioo s t, ∀ k : ℤ,
      AddCircle.fourierCoeffOn two_pi_pos (fun x => (↑(deriv (u τ) x) : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w τ x : ℂ)) k) :
    let γ := fun τ a : ℝ => if a ∈ Ico 0 (2*π) ∧ v τ a = 0 then max (-deriv (v τ) a) 0 else 0
    let W := fun τ (Q : ℝ → ℝ) (x r : ℝ) =>
      (Q x + Q (x+r) - 2/r * (∫ b in x..x+r, Q b)) *
        (max (v τ x) 0 * max (-v τ (x+r)) 0) / r^4
    ∃ E : ℝ → ℝ, (∀ τ ∈ Icc s t, Summable (fun a => γ τ a ^ 2) ∧
      Tendsto (fun η => (∫ x in (0:ℝ)..2*π, max (v τ x) 0 *
        ∫ r in Ioi η, max (-v τ (x+r)) 0 / r^4) -
        ((∑' a, γ τ a ^ 2)/6) * log (1/η)) (𝓝[>] 0) (𝓝 (E τ))) ∧
      ∀ τ ∈ Ioo s t, ∃ Q : ℝ → ℝ, Continuous Q ∧ Function.Periodic Q (2*π) ∧
        (∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (Q x : ℂ)) k =
          (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
            AddCircle.fourierCoeffOn two_pi_pos (fun x => (↑(w τ x-v τ x) : ℂ)) k) ∧
        Integrable (Function.uncurry (W τ Q))
          ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
        Summable (fun a => deriv (u τ) a * γ τ a ^ 2) ∧ Ray.dissipation (v τ) ≠ ⊤ ∧
        DifferentiableAt ℝ E τ ∧ deriv E τ + 2/π * (Ray.dissipation (v τ)).toReal ≤
          (∑' a, deriv (u τ) a * γ τ a ^ 2)/6 +
          2 * (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), W τ Q x r) := by sorry

end DeGregorio.Flux

namespace DeGregorio.Tube

/-- Section 6, tested mass and strain at a crossing. -/
theorem tube_strain {w v q : ℝ → ℝ} {z K R a γ σ : ℝ}
    (hw : ContDiff ℝ ∞ w) (pw : Function.Periodic w (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π))
    (hq : Continuous q) (pq : Function.Periodic q (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w x : ℂ)) n)
    (he : Ray.dissipation v ≠ ⊤) (ha : 0 < a) (hs : a ≤ 2*π) (hg : 0 < γ)
    (ho : σ = 1 ∨ σ = -1) (hk : 1 ≤ K) (hr : 1 ≤ R)
    (hu : ∀ r ∈ Icc 0 (4*a), γ*r ≤ v (z+σ*r) ∧ v (z+ -(σ*r)) ≤ -(γ*r))
    (hb : ∀ x, |x-z| ≤ 3*a → |w x| ≤ |x-z| * K)
    (hl : ∀ x, |x-z| ≤ 2 → min (|w x|) (|w x-v x|) ≤ K * |x-z| / R ∨
      (max (w x) 0 ≤ max (v x) 0 ∧ max (-w x) 0 ≤ max (-v x) 0)) :
    let M := 1 + ∫ x in (0:ℝ)..2*π, |w x|
    let D := (Ray.dissipation v).toReal
    let n := ⌈log 4+1-log a⌉₊
    let C := (2*exp 1)^(5/2:ℝ)*(3*exp 1*((n:ℝ)+1))
    ((R^4)⁻¹ ≤ a → (n:ℝ) ≤ 5+4*log R) ∧
    (∀ l ∈ Icc (3*a) 2,
      (∫ r in (0:ℝ)..l, max (-w (z+r)) 0) + (∫ r in (0:ℝ)..l, max (w (z-r)) 0) ≤
      2*C/(a*√γ)*√D*l^2*√l + K*(l^2/R)) ∧
    (4*M ≤ q z → 4*K ≤ q z → 2*C*q z ≤ K*R*a →
      γ*(q z)^7 ≤ 256*K^2*R^2*M^3*D) := by sorry

end DeGregorio.Tube

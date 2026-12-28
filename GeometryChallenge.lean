module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Disjoint assignment and same-sign separation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical

namespace DeGregorio

structure SignArc (f : ℝ → ℝ) (a b : ℝ) : Prop where
  length : a < b
  left : f a = 0
  right : f b = 0
  interior : ∀ y ∈ Ioo a b, f y ≠ 0

def incident (f : ℝ → ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | SignArc f z.1 z.2 ∧ (z.1 ∈ S ∨ z.2 ∈ S)}

namespace Gaps

def successor (R : Set ℝ) (x : ℝ) := sInf (R ∩ Ioi x)

end Gaps

def rightEnds (f : ℝ → ℝ) (E : Set ℝ) := {b | ∃ a, (a,b) ∈ incident f E}
def arcLeft (f : ℝ → ℝ) (b : ℝ) := sSup {a | SignArc f a b}
def arcSign (f : ℝ → ℝ) (b : ℝ) := Real.sign (f ((arcLeft f b + b) / 2))

def orientation (f : ℝ → ℝ) (E : Set ℝ) (z : ℝ) :=
  (arcSign f (Gaps.successor (rightEnds f E) z) - arcSign f z) / 2

def retained (f : ℝ → ℝ) (E : Set ℝ) :=
  {z | z ∈ rightEnds f E ∧ orientation f E z ≠ 0}

namespace Crossing

def principal (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) :=
  ∃ a b, (a,b) ∈ incident f E ∧ x ∈ Ioo a b

end Crossing
end DeGregorio

namespace DeGregorio.Local

/-- Section 9, assignment to the upward transitions. -/
theorem unique_assignment (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E) (hn : (retained f E).Nonempty) :
    ∃ a ∈ retained f E, orientation f E a = -1 ∧
    ∃ Z : Finset ℝ, ∃ L R : ↥Z → ℝ,
      (∀ x, x ∈ Z ↔ x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1) ∧
      (∀ i : ↥Z, L i ∈ retained f E ∧ R i ∈ retained f E ∧
        a ≤ L i ∧ L i < (i:ℝ) ∧ (i:ℝ) < R i ∧ R i ≤ a+2*π) ∧
      (∀ i j : ↥Z, (i:ℝ) < j → R i ≤ L j) ∧
      ∀ l r, (l,r) ∈ incident f E → l ∈ Ico a (a+2*π) →
        ∃! i : ↥Z, (L i ≤ l ∧ r ≤ (i:ℝ) ∧ ∀ t ∈ Ioo l r, f t < 0) ∨
          ((i:ℝ) ≤ l ∧ r ≤ R i ∧ ∀ t ∈ Ioo l r, 0 < f t) := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Sections 9 and 10, off-diagonal inverse cube bound. -/
theorem parallel_rays (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E) (hz : ∀ z ∈ E, f z = 0)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (x y : ℝ) (hx : x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1)
    (hy : y ∈ retained f E ∧ y ∈ Icc a (a+2*π) ∧ orientation f E y = 1)
    (hne : x ≠ y) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (A : Finset ℝ) (hA : ∀ z, z ∈ A ↔ z ∈ E ∧ z ∈ Icc (a-8*π) (a+2*π+8*π)) :
    let g := fun s => if Crossing.principal f E s then f s else 0
    let l := fun z => if ε = 1 then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun z r => if 0 < r ∧ r < l z then ε*g (z+ε*r) else 0
    let d := min |x-y| (2*π-|x-y|)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let K := fun p : ℝ × ℝ => v x p.1 * v y p.2 / (p.1+p.2+d)^3
    Integrable K μ ∧ (∫ p, K p ∂μ) ≤ 2 * ∑ z ∈ A,
      ∫ p : ℝ × ℝ, max (f (z-p.2)*f (z+p.1)) 0 / (p.1+p.2)^3 ∂μ := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, one-sided finite part at a marked center. -/
theorem masked_endpoint (f v : ℝ → ℝ) (B b : ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hl : ∀ x y, |deriv f x - deriv f y| ≤ B*|x-y|)
    (h₀ : f 0 = 0) (h₁ : f b = 0) (hs : b ∈ Ioc 0 (2*π))
    (hv : Continuous v) (hn : ∀ r, 0 ≤ v r) (hf' : ∀ r, v r ≤ |f r|)
    (ho : ∀ r, b ≤ r → v r = 0)
    (hi : (∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = 0) ∨
      ∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = |f r|) :
    ∃ s M : ℝ, 0 ≤ s ∧ s ≤ |deriv f 0| ∧
      Tendsto (fun r => v r/r) (𝓝[>] (0:ℝ)) (𝓝 s) ∧
      Tendsto (fun a => (∫ r in a..2*π, v r/r^2) - s*log (1/a))
        (𝓝[>] (0:ℝ)) (𝓝 M) ∧
      M ≤ (∫ r in (0:ℝ)..b, min ((deriv f r)^2/|f r|) (4*B)) + 14*|deriv f 0| := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, coefficient one in the localized Hardy estimate. -/
theorem disjoint_hardy (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (B S : ℝ) (hb : 0 < B) (hl : ∀ x y, |deriv f x - deriv f y| ≤ B*|x-y|)
    (hd : ∀ x, f x = 0 → |deriv f x| ≤ S)
    (Z : Finset ℝ) (hZ : ∀ z, z ∈ Z ↔
      z ∈ retained f E ∧ z ∈ Icc a (a+2*π) ∧ orientation f E z = 1) :
    let g := fun s => if Crossing.principal f E s then f s else 0
    let l := fun ε z => if ε = (1:ℝ) then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun ε z r => if 0 < r ∧ r < l ε z then ε*g (z+ε*r) else 0
    let s := fun ε z => limUnder (𝓝[>] (0:ℝ)) (fun r => v ε z r/r)
    let M := fun ε z => (∫ r in (0:ℝ)..2*π, (v ε z r - s ε z*r)/r^2) + s ε z*log (2*π)
    (∑ z ∈ Z, (M (-1) z + M 1 z)) ≤
      (∫ x in a..a+2*π, min ((deriv f x)^2/|f x|) (4*B)) + Z.card*(28*S) := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, the material cutoff correction. -/
theorem material_change (v f φ J : ℝ → ℝ) (s t C : ℝ) (hv : Continuous v) (hf : Continuous f)
    (hv' : ∀ r, 0 < r → |v r-s*r| ≤ C*r^2) (hf' : ∀ r, 0 < r → |f r-t*r| ≤ C*r^2)
    (h₀ : φ 0 = 0) (hL : φ (2*π) = 2*π) (hd : ∀ r, HasDerivAt φ (J r) r)
    (hc : Continuous J) (hp : ∀ r, 0 < J r) (he : ∀ r, f (φ r) = v r*J r)
    (hi : IntegrableOn (fun r => v r*(J r/φ r)^2 - v r/r^2) (Ioc 0 (2*π))) :
    t = s ∧
    (∫ x in (0:ℝ)..2*π, (f x-t*x)/x^2) = (∫ r in (0:ℝ)..2*π, (v r-s*r)/r^2) +
      s*log (J 0) + ∫ r in Ioc 0 (2*π), (v r*(J r/φ r)^2 - v r/r^2) := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, derivative of an assigned moment. -/
theorem moving_moment (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    (h₀ : ∀ x, X 0 x = x)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (E : Set ℝ) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (hE : ∀ x, x+2*π ∈ E ↔ x ∈ E)
    (a : ℝ) (ha : a ∈ retained (w 0) E) (hd : orientation (w 0) E a = -1)
    (z : ℝ) (hz : z ∈ retained (w 0) E ∧ z ∈ Icc a (a+2*π) ∧ orientation (w 0) E z = 1)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    let b := fun t => X t z
    let l := fun t => if ε = 1 then X t (sInf (retained (w 0) E ∩ Ioi z)) - b t
      else b t - X t (sSup (retained (w 0) E ∩ Iio z))
    let g := fun t x => if Crossing.principal (w t) (X t '' E) x then w t x else 0
    let v := fun t r => if 0 < r ∧ r < l t then ε*g t (b t+ε*r) else 0
    let U := fun t r => ε*(u t (b t+ε*r) - u t (b t))
    let s := fun t => limUnder (𝓝[>] (0:ℝ)) (fun r => v t r/r)
    let M := fun t => (∫ r in (0:ℝ)..2*π, (v t r - s t*r)/r^2) + s t*log (2*π)
    let D := fun t => s 0*deriv (u t) (b t) +
      2 * ∫ r in (0:ℝ)..2*π, v t r/r^2 * (deriv (u t) (b t+ε*r) - U t r/r)
    ContinuousOn D (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, s t = s 0 ∧
      Tendsto (fun η => (∫ r in η..2*π, v t r/r^2) - s 0*log (1/η))
        (𝓝[>] (0:ℝ)) (𝓝 (M t)) ∧ HasDerivWithinAt M (D t) (Icc 0 T) t := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, the reverse order across the cut. -/
theorem principal_order (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (Z : Finset ℝ) (hZ : ∀ z, z ∈ Z ↔
      z ∈ retained f E ∧ z ∈ Icc a (a+2*π) ∧ orientation f E z = 1)
    (W : ℝ) (hW : 1 ≤ W) (hw : ∀ x, ¬Crossing.principal f E x → |f x| ≤ W) :
    let g := fun x => if Crossing.principal f E x then f x else 0
    let l := fun ε z => if ε = (1:ℝ) then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun ε z r => if 0 < r ∧ r < l ε z then ε*g (z+ε*r) else 0
    let h := fun x y : ℝ => if x ≤ y then y-x else 2*π+y-x
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let H := fun x y => min (max (-x*y) 0) (|x| * W)
    let P := fun x y : ℝ => max (-x) 0 * max y 0
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), (P (f x) (f (x+r))-P (f (x+r)) (f x))/r^3) ≤
      (∫ r in Ioc (0:ℝ) π, (∫ x in (0:ℝ)..2*π,
        H (f x) (f (x+r))+H (f (x+r)) (f x))/r^3) +
      2*(1+∫ x in (0:ℝ)..2*π, |f x|)^2 +
      ∑ i : ↥Z, ∑ j : ↥Z, if h i j < 1 then
        ∫ q : ℝ × ℝ, v (-1) i q.1*v 1 j q.2/(q.1+q.2+h i j)^3 ∂μ else 0 := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, discarded work. -/
theorem discarded_bound (f v : ℝ → ℝ) (B b : ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hl : ∀ x y, |deriv f x - deriv f y| ≤ B*|x-y|)
    (h₀ : f 0 = 0) (h₁ : f b = 0) (hs : b ∈ Ioc 0 (2*π))
    (hv : Continuous v) (hn : ∀ r, 0 ≤ v r) (hf' : ∀ r, v r ≤ |f r|)
    (ho : ∀ r, b ≤ r → v r = 0)
    (hi : (∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = 0) ∨
      ∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = |f r|)
    (S W Y P : ℝ) (hs' : |deriv f 0| ≤ S) (hw : 1 ≤ W) (he : 1 ≤ Y)
    (hy : (∫ r in (0:ℝ)..b, min ((deriv f r)^2/|f r|) (4*B)) + 4*S ≤ Y)
    (o q : ℝ → ℝ) (hc : Continuous o) (hper : Function.Periodic o (2*π))
    (hm : ∀ x, |o x| ≤ W) (hd : ∀ x y, |o x-o y| ≤ P*|x-y|)
    (ha : ∀ x y, |x-y| ≤ 1 → |o x-o y| ≤ 4*W*Y*√|x-y|)
    (hq : Continuous q) (hr : Function.Periodic q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (o x : ℂ)) k) :
    let Q := fun x => π*q x
    let F := fun r => v r*((Q r-(∫ t in (0:ℝ)..r, Q t)/r)/r^2)
    IntegrableOn F (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), |F r|) ≤
      (20480*S+416)*W*(Y*(1+log Y)) := by sorry

end DeGregorio.Local

namespace DeGregorio.Local

/-- Section 9, source kernel. -/
theorem principal_exterior (b v q : ℝ → ℝ) (l P r y : ℝ)
    (hb : Continuous b) (hp : Function.Periodic b (2*π)) (hn : 0 ≤ P)
    (hm : ∀ t, |b t| ≤ P) (hl : ∀ s t, |b s-b t| ≤ P*|s-t|)
    (h₀ : b 0 = 0) (hv : Continuous v) (he : ∀ t ∈ Ioo (0:ℝ) l, v t = b t)
    (hz : ∀ t, l ≤ t → v t = 0) (hr : 0 < r)
    (hq : Continuous q) (ht : Function.Periodic q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (b x : ℂ)) k) :
    let U := fun a => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    let H := fun s => -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))
    let K := fun s => (log (1+r/s) - r/(r+s))/r^3
    let F := fun s => v r * (-b (-s)*K s) - v r * ((b s-v s)*H s)
    let Q := fun t => π*q t
    (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => v s * H s) (U a)) →
    Tendsto (fun a => ∫ s in U a, v s * H s) (𝓝[>] 0) (𝓝 y) →
    IntegrableOn F (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), F s) = v r*((Q r-(∫ t in (0:ℝ)..r, Q t)/r)/r^2) + v r*y := by sorry

end DeGregorio.Local

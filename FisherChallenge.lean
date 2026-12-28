module
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The Fisher finite part on the lift -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Classical

namespace DeGregorio.Fisher

/-- Section 6, the repeated middle node. -/
theorem divided_difference {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {l x r : ℝ}
    (hx : x ∈ Ioo l r) (hl : f l = 0) (he : f x = 0) (hr : f r = 0) :
    ∃ t ∈ Ioo l r, deriv f x = deriv (deriv (deriv f)) t * (x-l)*(x-r)/6 := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 6, the two sums over zeros. -/
theorem slope_sums {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {a b : ℝ} (hab : a ≤ b) :
    let Z := {x : ℝ // x ∈ Icc a b ∧ f x = 0}
    Summable (fun x : Z => √|deriv f x.val|) ∧
    Summable (fun x : Z => |deriv f x.val| * (1 + |log (|deriv f x.val|)|)) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 6, the arc finite part. -/
theorem two_poles {f : ℝ → ℝ} {B l r : ℝ} (hd : Differentiable ℝ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hv : ∀ x y, |deriv f x-deriv f y| ≤ B*|x-y|)
    (hlr : l < r) (hl : f l = 0) (hr : f r = 0)
    (hi : ∀ x ∈ Ioo l r, f x ≠ 0) :
    let E := fun x => (deriv f x)^2 / |f x| - |deriv f l|/(x-l) - |deriv f r|/(r-x)
    (∀ x ∈ Ioo l r, |E x| ≤ 4*B) ∧ IntervalIntegrable E volume l r ∧
    ∀ (x y : ℝ → ℝ), Tendsto x (𝓝[>] 0) (𝓝 l) → Tendsto y (𝓝[>] 0) (𝓝 r) →
      (∀ᶠ t in 𝓝[>] 0, x t ∈ Ioo l r ∧ y t ∈ Ioo l r) →
      Tendsto (fun t => (∫ v in x t..y t, (deriv f v)^2 / |f v|) +
        |deriv f l| * log (x t-l) + |deriv f r| * log (r-y t)) (𝓝[>] 0)
        (𝓝 ((∫ v in l..r, E v) + (|deriv f l|+|deriv f r|)*log (r-l))) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 6.1, absolute convergence of the Fisher information. -/
theorem family_finite {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (c : ℝ) :
    let A := {z : ℝ × ℝ // z.1 < z.2 ∧ f z.1 = 0 ∧ f z.2 = 0 ∧
      (∀ x ∈ Ioo z.1 z.2, f x ≠ 0) ∧ z.1 ∈ Ico c (c+2*π)}
    Countable A ∧ ∃ F : A → ℝ, Summable (fun z => |F z|) ∧
      ∀ z : A, Tendsto (fun η =>
        (∫ x in (z.val.1+η)..(z.val.2-η), (deriv f x)^2 / |f x|) -
        (|deriv f z.val.1| + |deriv f z.val.2|) * log (1/η)) (𝓝[>] 0) (𝓝 (F z)) := by sorry

end DeGregorio.Fisher

namespace DeGregorio

structure SignArc (f : ℝ → ℝ) (a b : ℝ) : Prop where
  length : a < b
  left : f a = 0
  right : f b = 0
  interior : ∀ y ∈ Ioo a b, f y ≠ 0

namespace Fisher

abbrev Arcs (f : ℝ → ℝ) (c : ℝ) :=
  {z : ℝ × ℝ // SignArc f z.1 z.2 ∧ z.1 ∈ Ico c (c+2*π)}

def density (f : ℝ → ℝ) (x : ℝ) := (deriv f x)^2 / |f x|

def remainder (f : ℝ → ℝ) (l r x : ℝ) :=
  density f x - |deriv f l|/(x-l) - |deriv f r|/(r-x)

def part (f : ℝ → ℝ) (l r : ℝ) :=
  (∫ t in l..r, remainder f l r t) + (|deriv f l|+|deriv f r|)*log (r-l)

def information (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, part f z.val.1 z.val.2

def entropy (s : ℝ) := s * (1 + |log s|)

def chargeSum (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, (entropy |deriv f z.val.1| + entropy |deriv f z.val.2|)

def mass (f : ℝ → ℝ) := 1 + ∫ x in (0:ℝ)..2*π, |f x|

def variation (f : ℝ → ℝ) (l r : ℝ) := ∫ x in l..r, |deriv f x|

def energy (f : ℝ → ℝ) (l r : ℝ) := ∫ x in l..r, (deriv f x)^2

def norm3 (f : ℝ → ℝ) :=
  √((∫ x in (0:ℝ)..2*π, (f x)^2) + energy (deriv (deriv f)) 0 (2*π))

def coefficient (f : ℝ → ℝ) (c S : ℝ) := 1 + 25*chargeSum f c + 4*S

def level (f : ℝ → ℝ) (c K₀ K₁ : ℝ) :=
  1 + mass f + information f c + K₁*log (K₀ + norm3 f)

end Fisher
end DeGregorio

namespace DeGregorio.Fisher

/-- Lemma 6.1, norms and growth from any root. -/
theorem fisher_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) :
    let Y := level f c K₀ K₁
    let W := sSup ((fun x => |f x|) '' Icc 0 (2*π))
    mass f + log (K₀+norm3 f) ≤ Y ∧
    W ≤ variation f 0 (2*π) ∧
    variation f 0 (2*π) ≤ √(mass f * Y) + 4*π*S ∧
    energy f 0 (2*π) ≤ W * Y + 8*π*S^2 ∧
    ∀ z, f z = 0 → (∀ x, |f x| ≤ |x-z| * Y) ∧
      ∀ l r, z ∈ Icc l r → r-l ≤ 2*π → energy f l r ≤ (r-l)*Y^2 := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 6.1, global strain bound and logarithmic modulus at zeros. -/
theorem strain_budget {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁)
    (hq : Continuous q) (hpq : Function.Periodic q (2*π)) (hh : ∀ k : ℤ,
      AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k)
    {R : ℝ} (hr : level f c K₀ K₁ ≤ R) :
    let W := sSup ((fun x => |f x|) '' Icc 0 (2*π))
    (∀ x, |q x| ≤ 36*(1+W)*(1+log R)) ∧
    ∀ z, f z = 0 → |q z| ≤ 48*R ∧
      ∀ x, 0 < |x-z| → |x-z| ≤ 1/4 →
        |q x-q z| ≤ 256*R*|x-z| * (1+|log (|x-z|)|) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 6, uniform estimates on a compact regular time interval. -/
theorem uniform_budget (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    {K₀ K₁ : ℝ} (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) :
    let Y := fun t => level (w t) (X t c) K₀ K₁
    let R := fun t => max (exp 1) (sSup (Y '' Icc 0 t))
    ContinuousOn Y (Icc 0 T) ∧ ContinuousOn R (Icc 0 T) ∧ MonotoneOn R (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, chargeSum (w t) (X t c) = chargeSum (w 0) c ∧
      (∀ z, w t z = 0 → |deriv (u t) z| ≤ 48*R T ∧
        (∀ x, |w t x| ≤ |x-z| * R T) ∧
        ∀ x, 0 < |x-z| → |x-z| ≤ 1/4 →
          |deriv (u t) x-deriv (u t) z| ≤ 256*R T*|x-z| * (1+|log (|x-z|)|)) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 7.1, differentiating the Fisher finite part. -/
theorem material_fisher (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
    let F := fun t => information (w t) (X t c)
    let D := fun t => -2 * (∫ x in (0:ℝ)..2*π, |w t x| * deriv (deriv (deriv (u t))) x) +
      2*(∑' x : ℝ, (if x ∈ Ico (X t c) (X t c+2*π) ∧ w t x = 0
        then |deriv (w t) x| else 0) * deriv (u t) x)
    ContinuousOn F (Icc 0 T) ∧ ContinuousOn D (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt F (D t) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt F (D t) t) := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 7.1, the two orders in the spatial source. -/
theorem spatial_fisher {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
    (hp : Function.Periodic f (2*π)) (hr : Function.Periodic q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k) :
    let p := fun x => max (f x) 0
    let n := fun x => max (-f x) 0
    let μ := (volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi (0:ℝ)))
    Integrable (fun v : ℝ × ℝ => n v.1 * p (v.1+v.2) / v.2^3) μ ∧
    Integrable (fun v : ℝ × ℝ => p v.1 * n (v.1+v.2) / v.2^3) μ ∧
    -2 * (∫ x in (0:ℝ)..2*π, |f x| * deriv (deriv q) x) =
      8/π * ∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ),
        (n x * p (x+r) - p x * n (x+r)) / r^3 := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Lemma 7.1, the Fisher identity. -/
theorem fisher_identity (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
    let p := fun t x => max (w t x) 0
    let n := fun t x => max (-w t x) 0
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => information (w s) (X s c))
      (2*(∑' x : ℝ, (if x ∈ Ico (X t c) (X t c+2*π) ∧ w t x = 0
        then |deriv (w t) x| else 0) * deriv (u t) x) +
        8/π * ∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ),
          (n t x * p t (x+r) - p t x * n t (x+r))/r^3) t := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 8, Hardy estimate with unit coefficient. -/
theorem hardy_endpoint {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {B b : ℝ} (hB : 0 < B)
    (hl : ∀ x y, |deriv f x-deriv f y| ≤ B*|x-y|) (hz : f 0 = 0)
    (hb : 0 < b) (he : f b = 0) :
    let s := |deriv f 0|
    IntervalIntegrable (fun t => |f t| / t^2) volume (s/B) b ∧
    (∫ t in (s/B)..b, |f t| / t^2) ≤ (∫ t in (0:ℝ)..b, min (density f t) (4*B)) + 4*s := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 8, absolute and signed Hardy estimates at any zero. -/
theorem hardy_absolute {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) {z : ℝ} (hz : f z = 0) :
    let k := min 1 |deriv f z| / (K₀+norm3 f)^4
    let A := fun x => |f (z+x)| / x^2
    let B := fun a : ℝ => (∫ x in {x | a < |x|}, Real.sign x * f (z+x) / x^2) -
      2*deriv f z*log (1/a)
    IntegrableOn A {x | k < |x|} ∧ ∃ v : ℝ, Tendsto B (𝓝[>] 0) (𝓝 v) ∧
      max |v| (∫ x in {x | k < |x|}, A x) ≤ (7 + 2*S^2 + 68*S)*level f c K₀ K₁ := by sorry

end DeGregorio.Fisher

namespace DeGregorio.Fisher

/-- Section 6, cubic separation estimate on the true solution. -/
theorem cubic_pairs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π))
    {c S K₀ K₁ r : ℝ} (hc : f c = 0) (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..2*π, max (f x) 0 * max (-f (x+r)) 0) ≤
      (level f c K₀ K₁ + 4*chargeSum f c)*level f c K₀ K₁*r^3 := by sorry

end DeGregorio.Fisher

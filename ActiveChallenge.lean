module
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Expanding zeros and the running Fisher level -/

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

namespace DeGregorio.Material

/-- Section 6, uniform time and space estimates at an expanding zero. -/
theorem active_strip (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (z U : ℝ) (hz : f z = 0)
    (hi : ∀ᶠ y in 𝓝 z, f y = 0 → y = z) :
    ∃ A B C γ : ℝ, 1024 ≤ A ∧ 1 ≤ B ∧ 1 ≤ C ∧ 0 < γ ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
    (_hw : ContDiff ℝ ∞ (Function.uncurry w)) (_hu : ContDiff ℝ ∞ (Function.uncurry u))
    (_hx : ContDiff ℝ ∞ (Function.uncurry X))
    (_pw : ∀ t, Function.Periodic (w t) (2*π)) (_pu : ∀ t, Function.Periodic (u t) (2*π))
    (_h₀ : ∀ x, X 0 x = x)
    (_he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (_ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (_hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (_hi : w 0 = f) (_hU : ∀ y, w 0 y = 0 → |deriv (u 0) y| ≤ U)
    (m R : ℝ) (_hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (_ht : T ≤ 1/(100*(1+m^2))) (_hs : 100*(10*(1+|m|))*T ≤ 1)
    (_ha : ∀ t ∈ Icc 0 T, 1 ≤ deriv (u t) (X t z))
    (K₀ K₁ : ℝ) (_hk : exp 1 ≤ K₀)
    (_hc : Fisher.coefficient f z (sSup ((fun x => |deriv f x|) '' Icc 0 (2*π))) ≤ K₁)
    (_hr : A ≤ R) (_he : R = max (exp 1)
      (sSup ((fun t => Fisher.level (w t) (X t z) K₀ K₁) '' Icc 0 T))),
    let L := 1 + log R
    let q := fun t => deriv (u t) (X t z)
    let K := B*L^3
    ∃ (v : ℝ → ℝ → ℝ) (a : ℝ → ℝ),
      let k := fun h : ℝ => cosh (h/2) / (4*sinh (h/2)^2)
      let D₀ := fun F : ℝ → ℝ => ∫⁻ r : ℝ, ∫⁻ s : ℝ, ENNReal.ofReal ((F r-F s)^2*k (r-s))
      let g := fun (n : ℝ → ℝ) (s : ℝ) => (∫ r in (0:ℝ)..exp s, n r)/(exp s)^(5/2:ℝ)
      let diss := fun w' : ℝ → ℝ =>
        (∫⁻ y in Ioc (0:ℝ) (2*π), ENNReal.ofReal (max (-w' y) 0) *
          D₀ (g (fun r => max (w' (y-r)) 0))) +
        (∫⁻ x in Ioc (0:ℝ) (2*π), ENNReal.ofReal (max (w' x) 0) *
          D₀ (g (fun r => max (-w' (x+r)) 0)))
      let D := fun t => (diss (v t)).toReal
      IntervalIntegrable D volume 0 T ∧
      (∫ t in (0:ℝ)..T, D t) ≤ C*(R^(2/5:ℝ)*L^3) ∧ ∀ t ∈ Icc 0 T,
      let M := Fisher.mass (w t)
      let b := X t z
      let n := ⌈log 4+1-log (a t)⌉₊
      let F := (2*exp 1)^(5/2:ℝ)*(3*exp 1*((n:ℝ)+1))
      (∫ x in (0:ℝ)..2*π, max (v t x) 0 *
        ∫ r in Ioi ((R^10)⁻¹), max (-v t (x+r)) 0 / r^4) ≤ C*(R^(2/5:ℝ)*L^3) ∧
      Continuous (v t) ∧ Function.Periodic (v t) (2*π) ∧ diss (v t) ≠ ⊤ ∧
      0 < a t ∧ a t ≤ 2*π ∧ 2*F*q t ≤ K*R*a t ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ r ∈ Icc 0 (4*a t),
        γ*r ≤ v t (b+σ*r) ∧ v t (b+ -(σ*r)) ≤ -(γ*r)) ∧
      (∀ x, |x-b| ≤ 3*a t → |w t x| ≤ |x-b| * K) ∧
      (∀ x, |x-b| ≤ 2 → min (|w t x|) (|w t x-v t x|) ≤ K * |x-b| / R ∨
        (max (w t x) 0 ≤ max (v t x) 0 ∧ max (-w t x) 0 ≤ max (-v t x) 0)) ∧
      (4*M ≤ q t → 4*K ≤ q t → γ*q t^7 ≤ 256*K^2*R^2*M^3*D t) := by sorry


/-- Section 6, logarithmic height and integrated strain. -/
theorem sublinear_height (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (z U K₀ K₁ : ℝ) (hz : f z = 0) (hk : exp 1 ≤ K₀)
    (hc : Fisher.coefficient f z (sSup ((fun x => |deriv f x|) '' Icc 0 (2*π))) ≤ K₁) :
    ∃ A C : ℝ, 1024 ≤ A ∧ 1 ≤ C ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
    (_hw : ContDiff ℝ ∞ (Function.uncurry w)) (_hu : ContDiff ℝ ∞ (Function.uncurry u))
    (_hx : ContDiff ℝ ∞ (Function.uncurry X))
    (_pw : ∀ t, Function.Periodic (w t) (2*π)) (_pu : ∀ t, Function.Periodic (u t) (2*π))
    (_h₀ : ∀ x, X 0 x = x)
    (_he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (_ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (_hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (_hi : w 0 = f) (_hU : ∀ y, w 0 y = 0 → |deriv (u 0) y| ≤ U)
    (m R : ℝ) (_hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (_ht : T ≤ 1/(100*(1+m^2))) (_hs : 100*(10*(1+|m|))*T ≤ 1)
    (_hr : A ≤ R) (_he : R = max (exp 1)
      (sSup ((fun t => Fisher.level (w t) (X t z) K₀ K₁) '' Icc 0 T))),
    let L := 1+log R
    let sup := fun g : ℝ → ℝ => sSup ((fun x => |g x|) '' Icc 0 (2*π))
    ∀ s ∈ Icc 0 T,
      Fisher.mass (w s) ≤ A*R^(1/5:ℝ)*L^2 ∧
      log (K₀+Fisher.norm3 (w s)) ≤ C*(R^(17/30:ℝ)*L^4) ∧
      (∫ t in (0:ℝ)..s, 1+sup (w t)+sup (deriv (u t))) ≤ C*(R^(17/30:ℝ)*L^4) := by sorry


/-- Section 8, moments on an expanding trajectory. -/
theorem growing_strain (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (z U : ℝ) (hz : f z = 0)
    (hi : ∀ᶠ y in 𝓝 z, f y = 0 → y = z) :
    ∃ A B : ℝ, 1024 ≤ A ∧ 1 ≤ B ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
    (_hw : ContDiff ℝ ∞ (Function.uncurry w)) (_hu : ContDiff ℝ ∞ (Function.uncurry u))
    (_hx : ContDiff ℝ ∞ (Function.uncurry X))
    (_pw : ∀ t, Function.Periodic (w t) (2*π)) (_pu : ∀ t, Function.Periodic (u t) (2*π))
    (_h₀ : ∀ x, X 0 x = x)
    (_he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (_ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (_hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (_hi : w 0 = f) (_hU : ∀ y, w 0 y = 0 → |deriv (u 0) y| ≤ U)
    (m R : ℝ) (_hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (_ht : T ≤ 1/(100*(1+m^2))) (_hs : 100*(10*(1+|m|))*T ≤ 1)
    (_ha : ∀ t ∈ Icc 0 T, 1 ≤ deriv (u t) (X t z))
    (K₀ K₁ : ℝ) (_hk : exp 1 ≤ K₀)
    (_hc : Fisher.coefficient f z (sSup ((fun x => |deriv f x|) '' Icc 0 (2*π))) ≤ K₁)
    (_hr : A ≤ R) (_he : R = max (exp 1)
      (sSup ((fun t => Fisher.level (w t) (X t z) K₀ K₁) '' Icc 0 T))),
    let q := fun t => deriv (u t) (X t z)
    let C := B*(1+log R)^12
    (∫ t in (0:ℝ)..T, √(q t^7)) ≤ C*R^(7/5:ℝ) ∧
    (∫ t in (0:ℝ)..T, q t) ≤ C*R^(2/5:ℝ) ∧
    (∫ t in (0:ℝ)..T, q t^2) ≤ C*R^(4/5:ℝ) ∧
    ∃ P : ℝ → ℝ, ContinuousOn P (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ P t ∧ HasDerivAt q ((q t^2+m^2)/2-P t) t) ∧
      (∫ t in (0:ℝ)..T, 1+P t) ≤ 2*C*R^(4/5:ℝ) ∧
      (∫ t in (0:ℝ)..T, (1+P t)/q t) ≤ 2*C*R^(2/5:ℝ) ∧
      (∫ t in (0:ℝ)..T, (1+P t)/q t^2) ≤ 1+(2+m^2)*T := by sorry

end DeGregorio.Material

namespace DeGregorio

/-- Section 8, the first same-sign estimate. -/
theorem rough_same_sign (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, ∃ W U Y : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry W) ∧ ContDiff ℝ ∞ (Function.uncurry U) ∧
      ContDiff ℝ ∞ (Function.uncurry Y) ∧ (∀ s, Function.Periodic (W s) (2 * π)) ∧
      (∀ s, Function.Periodic (U s) (2 * π)) ∧ (∀ x, Y 0 x = x) ∧
      (∀ s ∈ Icc 0 t, W s = w s ∧ U s = u s ∧ Y s = X s) ∧
      (∀ s ∈ Icc 0 t, ∀ x, deriv (fun r => W r x) s + U s x * deriv (W s) x =
        deriv (U s) x * W s x) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ x, deriv (fun v => Y v x) r = U r (Y r x)) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun y => ((deriv (U r) y : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (W r y : ℂ)) n))
    (c K₀ K₁ : ℝ) (hc : w 0 c = 0) (h₀ : exp 1 ≤ K₀)
    (h₁ : Fisher.coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) (z : ℝ)
    (hz : ¬ ∃ M : ℝ, ∀ᶠ y in 𝓝 z, ∀ t ∈ Ico 0 T, |w t (X t y)| ≤ M) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    let R := fun t => max (exp 1)
      (sSup ((fun v => Fisher.level (w v) (X v c) K₀ K₁) '' Icc 0 t))
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let A := fun s => ∫ p : ℝ × ℝ, max (w s (X s z+1*p.1) * w s (X s z+(-1)*p.2)) 0 /
      (p.1+p.2)^3 ∂μ
    ∃ D C : ℝ, 1024 ≤ D ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T, D ≤ R t →
      IntervalIntegrable A volume 0 t ∧
        (∫ s in (0:ℝ)..t, A s) ≤ C*(R t^(16/15:ℝ)*(1+log (R t))^18) := by sorry


/-- Section 11, boundedness from the large-level inequality. -/
theorem norm_from_saving (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, ∃ W U Y : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry W) ∧ ContDiff ℝ ∞ (Function.uncurry U) ∧
      ContDiff ℝ ∞ (Function.uncurry Y) ∧ (∀ s, Function.Periodic (W s) (2 * π)) ∧
      (∀ s, Function.Periodic (U s) (2 * π)) ∧ (∀ x, Y 0 x = x) ∧
      (∀ s ∈ Icc 0 t, W s = w s ∧ U s = u s ∧ Y s = X s) ∧
      (∀ s ∈ Icc 0 t, ∀ x, deriv (fun r => W r x) s + U s x * deriv (W s) x =
        deriv (U s) x * W s x) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ x, deriv (fun v => Y v x) r = U r (Y r x)) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun y => ((deriv (U r) y : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (W r y : ℂ)) n))
    (c K₀ K₁ : ℝ) (hc : w 0 c = 0) (h₀ : exp 1 ≤ K₀)
    (h₁ : Fisher.coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    let R := fun t => max (exp 1)
      (sSup ((fun v => Fisher.level (w v) (X v c) K₀ K₁) '' Icc 0 t))
    (∃ A C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ t ∈ Ico 0 T, A ≤ R t →
      R t ≤ C*(1 + R t^(1999/2000:ℝ)*(1+log (R t))^p +
        ∫ v in (0:ℝ)..t, R v*(1+log (R v)))) →
    ∃ M : ℝ, ∀ t ∈ Ico 0 T, Fisher.norm3 (w t) ≤ M := by sorry


/-- Section 8, sublinear same-sign bound from the rough moment budget. -/
theorem improved_same_sign (w u X : ℝ → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (h : ∀ t ∈ Ico 0 T, ∃ W U Y : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry W) ∧ ContDiff ℝ ∞ (Function.uncurry U) ∧
      ContDiff ℝ ∞ (Function.uncurry Y) ∧ (∀ s, Function.Periodic (W s) (2 * π)) ∧
      (∀ s, Function.Periodic (U s) (2 * π)) ∧ (∀ x, Y 0 x = x) ∧
      (∀ s ∈ Icc 0 t, W s = w s ∧ U s = u s ∧ Y s = X s) ∧
      (∀ s ∈ Icc 0 t, ∀ x, deriv (fun r => W r x) s + U s x * deriv (W s) x =
        deriv (U s) x * W s x) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ x, deriv (fun v => Y v x) r = U r (Y r x)) ∧
      (∀ s ∈ Icc 0 t, ∀ᶠ r in 𝓝 s, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun y => ((deriv (U r) y : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun y => (W r y : ℂ)) n))
    (c K₀ K₁ : ℝ) (hc : w 0 c = 0) (h₀ : exp 1 ≤ K₀)
    (h₁ : Fisher.coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) (z : ℝ)
    (hz : ¬ ∃ M : ℝ, ∀ᶠ y in 𝓝 z, ∀ t ∈ Ico 0 T, |w t (X t y)| ≤ M) (B : ℝ) (hb : 0 ≤ B) :
    let m := 1 / (2 * π) * ∫ x in (0 : ℝ)..(2 * π), w 0 x
    let k := 10 * (1 + |m|)
    T ≤ 1 / (100 * (1 + m ^ 2)) → 100 * k * T ≤ 1 →
    let R := fun t => max (exp 1)
      (sSup ((fun v => Fisher.level (w v) (X v c) K₀ K₁) '' Icc 0 t))
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let A := fun s => ∫ p : ℝ × ℝ, max (w s (X s z+1*p.1) * w s (X s z+(-1)*p.2)) 0 /
      (p.1+p.2)^3 ∂μ
    let κ := fun h : ℝ => cosh (h/2)/(4*sinh (h/2)^2)
    let F := fun (s ε v : ℝ) => (∫ r in (0:ℝ)..exp v, ε*w s (X s z+ε*r))/(exp v)^(3/2:ℝ)
    let E := fun s ε => (∫⁻ v : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal
      ((F s ε v-F s ε y)^2 * κ (v-y))).toReal
    ∃ D C : ℝ, 1024 ≤ D ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T, D ≤ R t →
      ∀ V : ℝ → ℝ, ContinuousOn V (Icc 0 t) →
      (∀ s ∈ Icc 0 t, Fisher.level (w s) (X s c) K₀ K₁ ≤ V s) →
      (∀ s ∈ Icc 0 t, ∀ ε, ε = 1 ∨ ε = -1 → E s ε ≤ V s) →
      (∫ s in (0:ℝ)..t, V s) ≤ B*(R t^(16/15:ℝ)*(1+log (R t))^18) →
      IntervalIntegrable A volume 0 t ∧
        (∫ s in (0:ℝ)..t, A s) ≤ C*(R t^(134/135:ℝ)*(1+log (R t))^50) := by sorry

end DeGregorio

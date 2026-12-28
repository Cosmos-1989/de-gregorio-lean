module
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite-part comparison along changing material intervals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff Classical

namespace DeGregorio.Material

def wrap (z x : ℝ) := toIcoMod two_pi_pos (z-π) x

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def cut (z l x : ℝ) := bump ((x-z)/l)
def keep (z l x : ℝ) := 1-cut z (4*l) x

def raw (f : ℝ → ℝ) (z l x : ℝ) :=
  f x * keep z l x + (x-z) * cut z l x

def insertAt (f : ℝ → ℝ) (z l x : ℝ) := raw f z l (wrap z x)

end DeGregorio.Material

namespace DeGregorio.Material

/-- Section 6, change of the ordered integral at a halving. -/
theorem dyadic_step (w u X : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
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
    (z l B M : ℝ) (hz : w 0 z = 0) (hd : deriv (w 0) z = 0)
    (hl : 0 < l) (hc : 8*(2*l) ≤ 1) (hi : ∀ x, |x-z| ≤ 32*(2*l) → w 0 x = 0 → x = z)
    (hb : 0 < B) (hp : ∀ x y, |deriv (w 0) x-deriv (w 0) y| ≤ B*|x-y|)
    (hm : 4 ≤ M) (hg : ∀ x, |w T x| ≤ M*|x-X T z|)
    (hj : deriv (X T) z*(2*l) ≤ 1/16)
    (hs : ∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ 32*(2*l) →
      deriv (X t) z/2 ≤ deriv (X t) y ∧ deriv (X t) y ≤ 2*deriv (X t) z)
    (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hg' : ContDiff ℝ ∞ g) (pg : Function.Periodic g (2*π))
    (h₁ : ∀ x, f (X T x) = insertAt (w 0) z (2*l) x * deriv (X T) x)
    (h₂ : ∀ x, g (X T x) = insertAt (w 0) z l x * deriv (X T) x) :
    let P := fun (v : ℝ → ℝ) η => ∫ x in (0:ℝ)..2*π, max (v x) 0 *
      ∫ r in Ioi η, max (-v (x+r)) 0 / r^4
    let A := (∑' a, (if a ∈ Ico 0 (2*π) ∧ w 0 a = 0 then max (-deriv (w 0) a) 0 else 0)^2)/6
    (∀ η, 0 < η → P g η ≤ P f η + 17160*M*(4096*B*l)) ∧
    ∃ E F : ℝ, Tendsto (fun η => P f η-A*log (1/η)) (𝓝[>] 0) (𝓝 E) ∧
      Tendsto (fun η => P g η-A*log (1/η)) (𝓝[>] 0) (𝓝 F) ∧ F ≤ E + 17160*M*(4096*B*l) := by sorry

end DeGregorio.Material

namespace DeGregorio.Material

/-- Section 6, integration across profile updates. -/
theorem controlled_switches {T C : ℝ} {i : ℝ → ℕ} {F P : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (ht : 0 ≤ T) (hT : T ≤ 1)
    (hi : MonotoneOn i (Icc 0 T)) (h₀ : i 0 = 0)
    (hC : 0 ≤ C) (hc : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hj : ∀ n t, t ∈ Icc 0 T → i t ≤ n → F (n+1) t ≤ F n t)
    (he : 0 ≤ F (i T) T) (hg : IntervalIntegrable G volume 0 T)
    (hg' : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (hp : ∀ n, IntervalIntegrable (P n) volume 0 T)
    (hp' : ∀ t ∈ Icc 0 T, 0 ≤ P (i t) t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt (F (i t)) d t ∧
      d + P (i t) t ≤ C*F (i t) t + G t) :
    (∫ t in (0:ℝ)..T, P (i t) t) ≤ exp C * (F 0 0 + ∫ t in (0:ℝ)..T, G t) := by sorry

end DeGregorio.Material

namespace DeGregorio.Boost

/-- Section 8, the improved strain modulus. -/
theorem holder_modulus {f q : ℝ → ℝ} {z R A : ℝ}
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hq : ContDiff ℝ ∞ q) (pq : Function.Periodic q (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) n)
    (hg : (∫ t in (0:ℝ)..2*π, (deriv f t)^2) ≤ 8*R^2)
    (hr : 1 ≤ R) (ha : 0 ≤ A)
    (h : ∀ x, |f x| ≤ A*√(|x-z| * √|x-z|) ∧ |f x| ≤ 4*A)
    (x : ℝ) (hu : |x-z| ≤ 1/4) :
    |q x-q z| ≤ 1056*A*√(|x-z| * √|x-z|)*log R + 16/R := by sorry

end DeGregorio.Boost

namespace DeGregorio.Material

/-- Lemma 6.2, transfer under the accumulated strain bound. -/
theorem physical_radius (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
    (hq : ∀ s ∈ Icc 0 T, 0 ≤ deriv (u s) (X s c))
    (h A cap : ℝ) (hs : 0 < h) (hl : h ≤ cap) (ha : h / deriv (X T) c ≤ A)
    (hg : ∀ y, |X T y-X T c| ≤ h →
      (∫ s in (0:ℝ)..T, |deriv (u s) (X s y)-deriv (u s) (X s c)|) ≤ log (5/4)) :
    let J := fun t => deriv (X t)
    let test := fun m : ℕ => ∀ t ∈ Icc 0 T,
      J t c * (A/2^m) < cap ∧ ∀ b, |b-c| ≤ 32*(A/2^m) →
        |log (J t b / J t c)| < log 2
    ∃ n : ℕ, IsLeast {m : ℕ | test m} n ∧ h/200 ≤ J T c * (A/2^n) := by sorry

end DeGregorio.Material

module
public import DeGregorio.ShellPayment

/-! # Integrated same-sign interactions along the flow -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

open scoped ContDiff

theorem same_sign_growth (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
    {B C K R : ℝ} {d D V : ℝ → ℝ} (hb : 1 ≤ B) (hc' : 1 ≤ C)
    (hk : 1 ≤ K) (hr : 0 < R)
    (hd : IntervalIntegrable D volume 0 T) (hn : ∀ s ∈ Icc 0 T, 0 ≤ D s) :
    let q := fun t => deriv (u t) (X t c)
    let m := (AddCircle.fourierCoeffOn two_pi_pos (fun y => (w 0 y : ℂ)) 0).re
    let f := fun t ε r => w t (X t c + ε*r)
    let M := fun t => 1 + ∫ y in (0:ℝ)..2*π, |w t y|
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let A := fun t => ∫ p : ℝ × ℝ, max (f t 1 p.1 * f t (-1) p.2) 0 / (p.1+p.2)^3 ∂μ
    let H := fun t => 1 + ∫ v in (0:ℝ)..t, V v / ((q t)⁻¹ + (t-v))
    let N := fun t => 1 + B^162/q t^2 + B^30*H t/q t^2 + B^120/q t
    let testedAt := fun L : ℝ → ℝ => ∀ t ∈ Icc 0 T, ∀ r ∈ Ioc (0:ℝ) 1, d t < r →
      (∫ s in (0:ℝ)..r, max (-f t 1 s) 0) + (∫ s in (0:ℝ)..r, max (f t (-1) s) 0) ≤
        K*(√(D t)*L t*r^2*√r + r^2/R)
    (∀ t ∈ Icc 0 T, 1 ≤ q t ∧ q t ≤ R) →
    (∀ t ∈ Icc 0 T, ∀ y, |w t y| ≤ |y-X t c| * R) →
    (∀ t ∈ Icc 0 T, ∀ y, |y-X t c| ≤ d t → |w t y| ≤ |y-X t c| * K) →
    (∀ t ∈ Icc 0 T, ∀ ε : ℝ, |ε| = 1 → ∃ (n : ℕ) (U : ℝ) (a b : Fin n → ℝ),
      0 ≤ U ∧ U+2*(n:ℝ)*(|m|+2+√(2*(1+2*log (1+2*R)))) ≤ K ∧
      (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1 ∧
        ((∀ s ∈ Ioo (a i) (b i), 0 ≤ ε*f t ε s) ∨ (∀ s ∈ Ioo (a i) (b i), ε*f t ε s ≤ 0))) ∧
      ∀ s ∈ Ioo (0:ℝ) 1, |ε*f t ε s| ≤ U ∨ ∃ i, s ∈ Ioo (a i) (b i)) →
    q 0 + (2+m^2)*T ≤ C →
    (∫ s in (0:ℝ)..T, q s) ≤ C*B^54 →
    (∫ s in (0:ℝ)..T, 1+(2*M s)^2) ≤ C*B^54 →
    (∫ s in (0:ℝ)..T, D s) ≤ C*B^54 →
    (testedAt (fun t => B^135/q t) →
      (∫ s in (0:ℝ)..T, A s) ≤ 12*K^2*(2*C+2*C)*B^144) ∧
    (log (1+T)+log R+(2+m^2)*T ≤ C → (∫ s in (0:ℝ)..T, (q s)^2) ≤ C*B^108 →
      ContinuousOn V (Icc 0 T) → (∀ s ∈ Icc 0 T, 0 ≤ V s) →
      (∫ s in (0:ℝ)..T, V s) ≤ C*B^144 → testedAt N →
      (∫ s in (0:ℝ)..T, A s) ≤ 12*K^2*(2*C+(6*C+C^2))*B^134) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  intro q m f M μ A H N testedAt ha hl hl' hg ht hq hf hi
  have tr : Trial w u X c T K R d D := by
    refine ⟨h,hc,fun s hs => (ha s hs).1,fun s hs => ?_,hd,hn⟩
    refine ⟨(h.holds s hs).w_data,hk,hr,hl s hs,hl' s hs,?_⟩
    intro ε hε
    obtain ⟨n,U,a,b,hU,he',hs',hb'⟩ := hg s hs ε hε
    refine ⟨n,U,a,b,⟨zero_lt_one,hU,hs',hb'⟩,?_⟩
    change U+2*(n:ℝ)*factor (Fourier.mean (w s)) R ≤ K
    rw [(h.shrink hs).mean]
    exact he'
  exact ⟨fun hs => tr.rough hb hc' ht hq hf hi hs,
    fun hx' hp hv hu' hm hs => tr.improved hb hc' ht hx' hq hp (fun s he' => (ha s he').2)
      hv hu' hm hf hi hs⟩

theorem radial_split {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ r, 0 < r → 0 ≤ f r) (hp : ∀ r, 0 < r → 0 ≤ g r)
    {E U H M : ℝ} (he : 0 ≤ E) (hu : 0 ≤ U) (hh : 0 ≤ H) (hm : 0 ≤ M) :
    let m := fun t => (∫ r in (0:ℝ)..t, f r)*(∫ r in (0:ℝ)..t, g r)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let I := fun p : ℝ × ℝ => f p.1 * g p.2 / (p.1+p.2)^3
    (∀ r ∈ Ioc (0:ℝ) 1, m r ≤ E*r^4 + U*r^3*√r) →
    (∀ r ∈ Ioc (0:ℝ) 1, m r ≤ H*r^2) →
    (∀ r : ℝ, 1 < r → m r ≤ M*r^2) →
    Integrable I μ ∧ ∀ a : ℝ, 0 < a → (∫ p, I p ∂μ) ≤ 3*(E+2*U*√a+H/a+M) := by
  intro m μ I h₁ h₂ h₃
  have h : Bounds f g E U H M := ⟨hf,hg,hn,hp,he,hu,hh,hm,h₁,h₂,h₃⟩
  exact ⟨(h.split zero_lt_one).1,fun _ ha => (h.split ha).2⟩

end DeGregorio.Shell

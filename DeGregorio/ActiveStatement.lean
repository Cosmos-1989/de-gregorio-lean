module
public import DeGregorio.MomentCost

/-! # The simultaneous time and space estimates at an isolated expanding root -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


open scoped ContDiff ENNReal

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
      (4*M ≤ q t → 4*K ≤ q t → γ*q t^7 ≤ 256*K^2*R^2*M^3*D t) := by
  obtain ⟨p⟩ := plan ⟨hf,pf⟩ U
  obtain ⟨d⟩ := seed p ⟨hf,pf⟩ (show IsolatedZero f z from ⟨hz,hi⟩)
  let A := max d.threshold (4*Fisher.chargeSum f z)
  have hA : 1024 ≤ A := (d.scale (le_max_left _ _)).big
  refine ⟨A,d.outer,d.bill,Seed.gamma (f:=f) (z:=z),hA,d.outer_one,d.bill_one,
    Seed.slope_pos,?_⟩
  intro w u X T hT hw hu hx pw pu h₀ he ho hh hif hU m R hm ht hs ha K₀ K₁ hk hc hr heq
  subst f
  change Fourier.mean (w 0) = m at hm
  subst m
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  obtain ⟨g,e⟩ := active_level h ⟨ht,hs⟩ hz hk hc hU ha heq (hA.trans hr)
    ((le_max_right _ _).trans hr)
  have hd : d.threshold ≤ R := (le_max_left _ _).trans hr
  obtain ⟨v,hv⟩ := d.witness g e hd
  intro L q K
  refine ⟨v,d.strip X R,hv.integrable,hv.total,fun t ht' => ?_⟩
  obtain ⟨σ,hs',hi'⟩ := hv.test t ht'
  exact ⟨hv.retained t ht',hs'.test_cont,hs'.per,hs'.finite,hs'.core.length,hs'.short,d.price_test g e hd ht',
    ⟨σ,hs'.core.direction,fun r h' => ⟨hs'.core.plus r h',hs'.core.minus r h'⟩⟩,
    hi'.local_bound,hs'.loss,d.seventh g e hd hv ht'⟩

end DeGregorio.Material

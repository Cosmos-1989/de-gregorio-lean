module
public import DeGregorio.FisherInteraction

/-! # The two orders in the spatial term of Lemma 7.1 -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Classical
namespace DeGregorio.Fisher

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
        (n x * p (x+r) - p x * n (x+r)) / r^3 := by
  intro p n μ
  have hv : SmoothDatum f := ⟨hf,hp⟩
  refine ⟨?_,pair_absolute hv,?_⟩
  · have ha := pair_absolute (neg_data hv)
    apply ha.congr
    exact Eventually.of_forall (fun v => by
      simp only [p,n,Function.uncurry,weightedPair,Flux.pair,Pi.neg_apply,neg_neg])
  have he := source_pair hv (show SmoothDatum q from ⟨hq,hr⟩) hh
  simp only [source,interaction,signedPair,Flux.pair,Pi.neg_apply,neg_neg] at he
  exact he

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
          (n t x * p t (x+r) - p t x * n t (x+r))/r^3) t := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  intro p n t ht
  have hd := h.fisher_pair_deriv hc ht
  have hw' : rootSum (w t) (X t c) (dx u t) =
      ∑' x : ℝ, (if x ∈ Ico (X t c) (X t c+2*π) ∧ w t x = 0
        then |deriv (w t) x| else 0) * deriv (u t) x := by
    apply tsum_congr
    intro x
    unfold weight dx
    split <;> simp
  rw [hw'] at hd
  simp only [interaction,signedPair,Flux.pair,Pi.neg_apply,neg_neg] at hd
  exact hd

end DeGregorio.Fisher

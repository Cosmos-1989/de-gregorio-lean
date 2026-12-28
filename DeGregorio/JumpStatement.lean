module
public import DeGregorio.InsertUpdate

/-! # Positive jump of the ordered finite part at a dyadic update -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


open scoped ContDiff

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
      Tendsto (fun η => P g η-A*log (1/η)) (𝓝[>] 0) (𝓝 F) ∧ F ≤ E + 17160*M*(4096*B*l) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  have hω : Gap (w 0) z (2*l) := ⟨h.profile_initial,hz,hd,by positivity,hc,hi⟩
  have hr := hω.shrink hl (by linarith : l ≤ 2*l)
  have hB : Band X T z (32*(2*l)) := ⟨by positivity,hs⟩
  have hM : Needle w u X T z (2*l) f :=
    ⟨h,hω,hj,hB,hω.smooth,⟨hf,pf⟩,h₁⟩
  have ht : dx X T z*l ≤ 1/16 := by
    change dx X T z*(2*l) ≤ 1/16 at hj
    linarith
  have hN : Needle w u X T z l g := ⟨h,hr,ht,hB.shrink le_rfl (by positivity)
    (by linarith),hr.smooth,⟨hg',pg⟩,h₂⟩
  have p : Profile (w 0) B := ⟨(contDiff_infty_iff_deriv.mp h.profile_initial.1).1,pw 0,hb,hp⟩
  intro P A
  obtain ⟨_,tf⟩ := profile_of_smooth hM.carry.final
  obtain ⟨_,tg⟩ := profile_of_smooth hN.carry.final
  refine ⟨fun _ he' => (hN.halve p hM hm hg).truncated he',
    energy f,energy g,?_,?_,hN.jump p hM hm hg⟩
  · have hf' := tf.energy_limit
    rw [hM.coefficient] at hf'
    exact hf'
  have hg'' := tg.energy_limit
  rw [hN.coefficient] at hg''
  exact hg''

end DeGregorio.Material

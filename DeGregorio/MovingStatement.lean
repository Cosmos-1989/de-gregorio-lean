module
public import DeGregorio.AssignedRate

/-! # The exact flux of an assigned ray for the original velocity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


open scoped ContDiff Classical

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
        (𝓝[>] (0:ℝ)) (𝓝 (M t)) ∧ HasDerivWithinAt M (D t) (Icc 0 T) t := by
  intro b l g v U s M D
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  have p : Cycle (w 0) E a := ⟨⟨h.profile_initial,hs,hE⟩,ha,hd⟩
  let i : p.Index := ⟨z,p.mark.mpr hz⟩
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) :
      D t = rate (p.arm w X ε i t) (speed ε u X i t) := by
    have hd' : SmoothDatum (u t) := ⟨h.final.hu.space t,pu t⟩
    have hj := (p.reparam (h.shrink ht) hε i).slope_eq
    unfold D rate work speed
    simp only [hj,relative_deriv hε hd',mul_zero,add_zero]
    rfl
  refine ⟨(p.rate_cont h hε i).congr eq,fun t ht => ?_⟩
  have hs' : s t = s 0 := (p.reparam (h.shrink ht) hε i).slope_eq
  obtain ⟨_,htip⟩ := p.arc_tip (h.shrink ht) hε i
  rw [eq t ht]
  refine ⟨hs',?_,p.moment_rate h hε i ht⟩
  rw [← hs']
  exact htip.cutoff_limit


theorem material_change (v f φ J : ℝ → ℝ) (s t C : ℝ) (hv : Continuous v) (hf : Continuous f)
    (hv' : ∀ r, 0 < r → |v r-s*r| ≤ C*r^2) (hf' : ∀ r, 0 < r → |f r-t*r| ≤ C*r^2)
    (h₀ : φ 0 = 0) (hL : φ (2*π) = 2*π) (hd : ∀ r, HasDerivAt φ (J r) r)
    (hc : Continuous J) (hp : ∀ r, 0 < J r) (he : ∀ r, f (φ r) = v r*J r)
    (hi : IntegrableOn (fun r => v r*(J r/φ r)^2 - v r/r^2) (Ioc 0 (2*π))) :
    t = s ∧
    (∫ x in (0:ℝ)..2*π, (f x-t*x)/x^2) = (∫ r in (0:ℝ)..2*π, (v r-s*r)/r^2) +
      s*log (J 0) + ∫ r in Ioc 0 (2*π), (v r*(J r/φ r)^2 - v r/r^2) := by
  obtain ⟨hs,hv₀⟩ := tip_of_bound hv hv'
  obtain ⟨ht,hf₀⟩ := tip_of_bound hf hf'
  have h : Reparam v f φ J := ⟨⟨_,hv₀⟩,⟨_,hf₀⟩,h₀,hL,hd,hc,hp,he⟩
  have heq := ht.symm.trans (h.slope_eq.trans hs)
  have hh := h.increment hi
  simp only [moment,partTo,radialPart,ht,hs,change,packet,raw] at hh
  exact ⟨heq,by linarith only [hh,congrArg (· * log (2*π)) heq]⟩

end DeGregorio.Local

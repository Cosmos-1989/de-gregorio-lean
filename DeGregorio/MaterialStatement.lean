module
public import DeGregorio.CoarseTrigger

/-! # Nested material intervals at an expanding zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

open scoped ContDiff

theorem dyadic_intervals (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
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
    {m a C R : ℝ} (hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (ht : T ≤ 1 / (100 * (1 + m ^ 2))) (hs : 100 * (10 * (1 + |m|)) * T ≤ 1)
    (ha : 0 < a) (hk : 65536 ≤ C) (hr : 1024 ≤ R)
    (hi : 2*deriv (u 0) c ^ 2 ≤ a*C)
    (ha' : ∀ t ∈ Icc 0 T, deriv (u t) (X t c) ∈ Icc 1 (48*R))
    (hv : ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t c| → |x-X t c| ≤ 1/4 →
      |deriv (u t) x-deriv (u t) (X t c)| ≤ 256*R*|x-X t c| * (1+|log (|x-X t c|)|)) :
    let J := fun t => deriv (X t) c
    let Q := fun t => deriv (u t) (X t c)
    let L := 1+log R
    ∃ n : ℝ → ℕ, MonotoneOn n (Icc 0 T) ∧ (n '' Icc 0 T).Finite ∧
      ∀ t ∈ Icc 0 T,
        let b := a/R/2^(n t)
        let d := J t*b
        w t (X t c) = 0 ∧ Q t^2 ≤ 2 * deriv (u 0) c ^ 2 * J t ∧
        Q t / (C*R*L^2) ≤ 64*d ∧ d ≤ 1/L^2 ∧
        (∀ s ∈ Icc 0 t, J s*(1+(t-s)*Q t/2)^2 ≤ 2*J t ∧
          ∀ y, |y-c| ≤ 32*b → J s/2 ≤ deriv (X s) y ∧ deriv (X s) y ≤ 2*J s) ∧
        (∀ x, |x-X t c| ≤ 16*d → ∃ y, |y-c| ≤ 32*b ∧ X t y = x) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  change Fourier.mean (w 0) = m at hm
  subst m
  have e : Expansion w u X T c := ⟨h,⟨ht,hs⟩,fun t h' => (ha' t h').1⟩
  have k : Scale C R a := ⟨hr,hk,ha⟩
  have hmod : Modulus u X T c R := hv
  have hf := lower e k hmod (ha' T (right_mem_Icc.mpr hT)).2 hi
  obtain ⟨_,hmono,_,hfin⟩ := schedule e hf.1 (div_pos ha k.level)
  intro J Q L'
  refine ⟨_,hmono,hfin,?_⟩
  intro t ht b d
  have et := e.shrink ht
  obtain ⟨⟨hb,hcap⟩,hl⟩ := lower et k (hmod.shrink ht.2) (ha' t ht).2 hi
  refine ⟨(et.flow.zero_iff c).mpr hc,et.quadratic,?_,hcap,
    fun s h' => ⟨et.backward s h',hb.bound s h'⟩,?_⟩
  · change Q t / (C*R*L'^2) ≤ 64 * J t * b at hl
    exact hl.trans_eq (mul_assoc _ _ _)
  intro x hx'
  apply hb.covers et.flow
  change |x-X t c| ≤ J t/2 * (32*b)
  exact hx'.trans_eq (by unfold d; ring)

end DeGregorio.Material

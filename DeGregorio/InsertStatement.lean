module
public import DeGregorio.InsertBand
public import DeGregorio.InsertTips

/-! # Insertion with exact matching of the downward crossings -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


open scoped ContDiff

theorem preserved {w u X : Field} {T z l : ℝ} {v : ℝ → ℝ}
    (h : RegularFlow w u X T) (g : Gap (w 0) z l)
    (p : Carried X T (insertAt (w 0) z l) v) : Flux.slope v = Flux.slope (w T) := by
  funext x
  by_cases hx : x ∈ Ico (0:ℝ) (2*π)
  · obtain ⟨y,hy,rfl⟩ := rep_onto h hx
    rw [p.slope_eq h hy,(true_carried h).slope_eq h hy,g.slope_eq]
  simp [Flux.slope,hx]

theorem artificial_tube (w u X : ℝ → ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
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
    (z l B K R : ℝ) (hz : w 0 z = 0) (hd : deriv (w 0) z = 0)
    (hl : 0 < l) (hc : 8*l ≤ 1) (hi : ∀ x, |x-z| ≤ 32*l → w 0 x = 0 → x = z)
    (hb : 0 < B) (hp : ∀ x y, |deriv (w 0) x-deriv (w 0) y| ≤ B*|x-y|)
    (hr : 1 ≤ R) (hk : 1 ≤ K) (ha : 128*B*l*R ≤ K) :
    ∃ v : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry v) ∧
      (∀ t, Function.Periodic (v t) (2*π)) ∧ ∀ t ∈ Icc 0 T,
      (∀ x, deriv (fun s => v s x) t + u t x * deriv (v t) x = deriv (u t) x * v t x) ∧
      (∀ x, (if x ∈ Ico 0 (2*π) ∧ v t x = 0 then max (-deriv (v t) x) 0 else 0) =
        if x ∈ Ico 0 (2*π) ∧ w t x = 0 then max (-deriv (w t) x) 0 else 0) ∧
      (let J := deriv (X t) z
       J*l ≤ 1/16 → (∀ s ∈ Icc 0 t, ∀ y, |y-z| ≤ 32*l →
         deriv (X s) z/2 ≤ deriv (X s) y ∧ deriv (X s) y ≤ 2*deriv (X s) z) →
       (∀ r ∈ Icc 0 (J*l/2), r/4 ≤ v t (X t z+r) ∧ v t (X t z-r) ≤ -(r/4)) ∧
       (∀ x, |x-X t z| ≤ 2 → v t x ≠ w t x →
         |x-X t z| ≤ 16*(J*l) ∧ |w t x| ≤ K*|x-X t z| / R)) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  have g : Gap (w 0) z l := ⟨h.profile_initial,hz,hd,hl,hc,hi⟩
  have p : Profile (w 0) B := ⟨(contDiff_infty_iff_deriv.mp h.profile_initial.1).1,pw 0,hb,hp⟩
  obtain ⟨v,e,hv⟩ := Characteristics.extension h g.smooth
  refine ⟨v,e.scalar,e.per,fun t ht => ⟨e.equation t (by rwa [uIcc_of_le hT]),
    congrFun (preserved (h.shrink ht) g (hv t ht)),?_⟩⟩
  intro J hn hm
  have n : Needle w u X t z l (v t) :=
    ⟨h.shrink ht,g,hn,⟨by positivity,hm⟩,hv t ht⟩
  obtain ⟨ht',_⟩ := n.tube p hr hk ha (a:=J*l/8)
    (div_pos n.pos (by norm_num)) (by change 8*(J*l/8) ≤ J*l; linarith)
  constructor
  · intro r hs
    have hj : r ∈ Icc 0 (4*(J*l/8)) := ⟨hs.1,by linarith only [hs.2]⟩
    simpa only [Tube.current,one_mul,one_div,inv_mul_eq_div,← sub_eq_add_neg] using
      And.intro (ht'.core.plus r hj) (ht'.core.minus r hj)
  intro x hs hv'
  obtain ⟨y,rfl⟩ := n.flow.onto x
  obtain ⟨hy,hq⟩ := n.region (by linarith only [hs,pi_gt_three]) hv'
  refine ⟨hq,(n.local_weak p (by linarith only [hy,hl])).trans ?_⟩
  rw [le_div_iff₀ (zero_lt_one.trans_le hr)]
  linarith only [mul_le_mul_of_nonneg_right ha (abs_nonneg (X t y-X t z))]

end DeGregorio.Material

module
public import DeGregorio.TubePower

/-! # An active strip, the signed tested mass, and the seventh power of strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

open scoped ContDiff

theorem AtZero.high {w v q : ℝ → ℝ} {z K R a γ σ : ℝ}
    (h : AtZero w v z K R a γ σ) (hi : Inner w z K (3*a)) (hr : 1 ≤ R)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert w q)
    (hm : 4*Fisher.mass w ≤ q z) (hk : 4*K ≤ q z)
    (hs : 2*factor (steps a)*q z ≤ K*R*a) :
    γ*(q z)^7 ≤ 256*K^2*R^2*Fisher.mass w^3*(dissipation v).toReal := by
  have ha := h.core.length
  have hg := h.core.slope
  have hk' := zero_lt_one.trans_le hi.k
  have hr' := h.r
  have hq' : 0 < q z := by linarith
  let N := R/(√γ*q z)
  have hn : 0 < N := by unfold N; positivity
  have hl : cost a γ ≤ K*N := by
    unfold N cost
    field_simp
    linarith only [hs]
  have ht := h.test (d:=3*a) le_rfl le_rfl hl
  refine seventh hi ht hr hn ENNReal.toReal_nonneg hq hp hh hm hk hg.le ?_
  unfold N
  apply le_of_eq
  field_simp
  rw [sq_sqrt hg.le]

theorem tube_strain {w v q : ℝ → ℝ} {z K R a γ σ : ℝ}
    (hw : ContDiff ℝ ∞ w) (pw : Function.Periodic w (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π))
    (hq : Continuous q) (pq : Function.Periodic q (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w x : ℂ)) n)
    (he : Ray.dissipation v ≠ ⊤) (ha : 0 < a) (hs : a ≤ 2*π) (hg : 0 < γ)
    (ho : σ = 1 ∨ σ = -1) (hk : 1 ≤ K) (hr : 1 ≤ R)
    (hu : ∀ r ∈ Icc 0 (4*a), γ*r ≤ v (z+σ*r) ∧ v (z+ -(σ*r)) ≤ -(γ*r))
    (hb : ∀ x, |x-z| ≤ 3*a → |w x| ≤ |x-z| * K)
    (hl : ∀ x, |x-z| ≤ 2 → min (|w x|) (|w x-v x|) ≤ K * |x-z| / R ∨
      (max (w x) 0 ≤ max (v x) 0 ∧ max (-w x) 0 ≤ max (-v x) 0)) :
    let M := 1 + ∫ x in (0:ℝ)..2*π, |w x|
    let D := (Ray.dissipation v).toReal
    let n := ⌈log 4+1-log a⌉₊
    let C := (2*exp 1)^(5/2:ℝ)*(3*exp 1*((n:ℝ)+1))
    ((R^4)⁻¹ ≤ a → (n:ℝ) ≤ 5+4*log R) ∧
    (∀ l ∈ Icc (3*a) 2,
      (∫ r in (0:ℝ)..l, max (-w (z+r)) 0) + (∫ r in (0:ℝ)..l, max (w (z-r)) 0) ≤
      2*C/(a*√γ)*√D*l^2*√l + K*(l^2/R)) ∧
    (4*M ≤ q z → 4*K ≤ q z → 2*C*q z ≤ K*R*a →
      γ*(q z)^7 ≤ 256*K^2*R^2*M^3*D) := by
  have H : AtZero w v z K R a γ σ :=
    ⟨hw.continuous,hv,pv,he,⟨hv.comp (continuous_const.add continuous_id),ha,hg,ho,
      fun t ht => (hu t ht).1,fun t ht => (hu t ht).2⟩,hs,zero_le_one.trans hk,
      zero_lt_one.trans_le hr,hl⟩
  refine ⟨steps_log hr,fun l ht => ?_,H.high ⟨⟨hw,pw⟩,hk,hb⟩ hr hq pq hh⟩
  have hh' := H.tested ht.1 ht.2
  rw [tested_eq] at hh'
  simp only [mass,Shell.neg,turn,current,neg_neg,← sub_eq_add_neg] at hh'
  exact hh'

end DeGregorio.Tube

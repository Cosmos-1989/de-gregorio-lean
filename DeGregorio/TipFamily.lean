module
public import DeGregorio.Tip

/-! # Summing triangles across the periodic seam -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

/-- Indexing by material labels keeps powers of the slopes fixed.
There is no condition on the location or radius at a zero weight. -/
structure Tips (f z s ρ : ℝ → ℝ) (ε : ℝ) : Prop where
  cont : Continuous f
  per : Function.Periodic f (2*π)
  positive : ∀ a, 0 ≤ s a
  inj : InjOn z (Function.support s)
  mem : ∀ a, 0 < s a → z a ∈ Ico 0 (2*π)
  small : ∀ a, 0 < s a → ρ a ≤ ε
  point : ∀ a, 0 < s a → Tip f (z a) (s a) (ρ a)

namespace Tips
variable {f z s ρ : ℝ → ℝ} {ε r x : ℝ} (h : Tips f z s ρ ε)
include h

theorem one {a b : ℝ} (hr : 0 < r) (hp : r ≤ 2*π)
    (ha : 0 < s a) (hb : 0 < s b) (he : r ≤ ρ a)
    (h₁ : Hit (z a) r x) (h₂ : Hit (z b) r x) : a = b := by
  obtain ⟨y,hy,cy,_⟩ := h₁.copy hr hp
  obtain ⟨u,hu,cu,_⟩ := h₂.copy hr hp
  have p := (h.point a ha).copy cy h.per
  have q := (h.point b hb).copy cu h.per
  have hh : |u-y| ≤ ρ a := by
    rw [abs_le]
    constructor <;> linarith only [hy.1,hy.2,hu.1,hu.2,he]
  have hx := p.unique hh q.zero
  subst u
  exact h.inj (show s a ≠ 0 from ha.ne') (show s b ≠ 0 from hb.ne')
    (cy.unique cu (h.mem a ha) (h.mem b hb))

theorem compare (S : Finset ℝ) (hr : 0 < r) (hp : r ≤ 2*π) (x : ℝ) :
    (∑ a ∈ S, s a ^ 2*ramp (ρ a) r * wrapped (z a) r x) ≤ pair f r x := by
  have hm (a : ℝ) (he : s a ^ 2*ramp (ρ a) r * wrapped (z a) r x ≠ 0) :
      0 < s a ∧ r ≤ ρ a ∧ Hit (z a) r x := by
    have ha : 0 < s a := (h.positive a).lt_of_ne (by
      intro hz
      exact he (by simp [← hz]))
    refine ⟨ha,le_of_not_ge (fun hh => he (by
      rw [ramp_zero (h.point a ha).length hh,mul_zero,zero_mul])),?_⟩
    exact of_not_not (fun hn => he (by rw [wrapped_zero hr.le hn,mul_zero]))
  by_cases hu : ∀ a ∈ S, s a ^ 2*ramp (ρ a) r * wrapped (z a) r x = 0
  · rw [Finset.sum_eq_zero hu]
    exact pair_nonneg ..
  push Not at hu
  obtain ⟨a,ha,hv⟩ := hu
  obtain ⟨hs,hl,hit⟩ := hm a hv
  rw [Finset.sum_eq_single_of_mem a ha (by
    intro b _ hn
    by_contra he
    obtain ⟨hb,_,hc⟩ := hm b he
    exact hn (h.one hr hp hs hb hl hit hc).symm)]
  obtain ⟨y,hy,cy,hb⟩ := hit.copy hr hp
  rw [hb]
  exact ((h.point a hs).copy cy h.per).triangle ⟨hr,hl⟩ hy

theorem lower (S : Finset ℝ) (hr : 0 < r) (hp : r ≤ 2*π) :
    (∑ a ∈ S, (s a ^ 2/6) * (ramp (ρ a) r / r)) ≤ mass f r/r^4 := by
  let F := fun a x => s a ^ 2*ramp (ρ a) r * wrapped (z a) r x
  have hc (a) : Continuous (F a) := continuous_const.mul (wrapped_continuous _ _)
  have he := intervalIntegral.integral_mono_on two_pi_pos.le
    ((continuous_finsetSum S (fun a _ => hc a)).intervalIntegrable (μ:=volume) 0 (2*π))
    ((pair_cont h.cont r).intervalIntegrable _ _) (fun x _ => h.compare S hr hp x)
  rw [intervalIntegral.integral_finsetSum (f := F) (fun a _ => (hc a).intervalIntegrable _ _)] at he
  refine le_trans ?_ (div_le_div_of_nonneg_right he (pow_nonneg hr.le 4))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  unfold F
  rw [intervalIntegral.integral_const_mul]
  rcases (h.positive a).eq_or_lt with ha|ha
  · simp [← ha]
  rw [wrapped_integral hr.le hp (h.mem a ha)]
  apply le_of_eq
  field_simp

end Tips
end DeGregorio.Flux

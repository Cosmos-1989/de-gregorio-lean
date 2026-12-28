module
public import DeGregorio.SameKernel
public import DeGregorio.ComparisonScales
public import DeGregorio.CompactDensity

/-! # An integrable bound for exterior sources up to a fixed radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Scale Ray


def pairCap (v p : ℝ → ℝ) (H : ℝ × ℝ → ℝ) (τ : ℝ) (q : ℝ × ℝ) :=
  4/τ^2 * H q + thin v p τ 0 q + thin p v τ 0 q.swap

variable {v p : ℝ → ℝ} {H : ℝ × ℝ → ℝ} {τ a T R B A η r s : ℝ}

theorem pair_cap_int (hv : Scale.Compact v R B T) (hp : Scale.Compact p R B T)
    (hi : Integrable H quadrant) (hc : (∫ q, H q ∂quadrant) ≤ A)
    (ht : 0 < τ) (ha : 0 < a) (hT : a ≤ T) :
    Integrable (pairCap v p H τ) quadrant ∧
    (∫ q, pairCap v p H τ q ∂quadrant) ≤ pairBudget R B A τ a T := by
  have hv' := hv.bounds (ha.trans_le hT)
  have hp' := hp.bounds (ha.trans_le hT)
  obtain ⟨hj,he⟩ := thin_cost hv' hp' ht le_rfl ha hT hp.2.2.1
  obtain ⟨hk,hd⟩ := thin_cost hp' hv' ht le_rfl ha hT hv.2.2.1
  have hm := hi.const_mul (4/τ^2)
  refine ⟨(hm.add hj).add hk.swap,?_⟩
  rw [show pairCap v p H τ = ((fun z => 4/τ^2*H z) + thin v p τ 0) +
    (thin p v τ 0 ∘ Prod.swap) by rfl]
  rw [integral_add' (hm.add hj) hk.swap,integral_add' hm hj,integral_const_mul]
  have hx : (∫ q, (thin p v τ 0 ∘ Prod.swap) q ∂quadrant) =
      ∫ q, thin p v τ 0 q ∂quadrant := integral_prod_swap _
  rw [hx,pairBudget]
  linarith only [he,hd,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4/τ^2)]

theorem cap_ge (hv : Density v R B) (hp : Density p R B) (hn : 0 ≤ H (r,s))
    (ht : 0 < τ) (hu : τ ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    H (r,s) ≤ pairCap v p H τ (r,s) := by
  have h₁ : 1 ≤ 4/τ^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [ht,hu]
  exact ((le_mul_of_one_le_left hn h₁).trans (le_add_of_nonneg_right
    (thin_pos (τ:=τ) hv hp le_rfl hr hs))).trans
    (le_add_of_nonneg_right (thin_pos (τ:=τ) hp hv le_rfl hs hr))

theorem cap_point (hv : Density v R B) (hp : Density p R B)
    (ht : 0 < τ) (hu : τ ≤ 1) (hr : 0 < r) (hs : 0 < s)
    (ha : direction η) (he : η*s ≤ 0 ∨ r < η*s)
    (hc : v r*p s/|r-η*s|^3 ≤ H (r,s)) :
    v r*p s*sameKernel η r s ≤ 4 * pairCap v p H τ (r,s) := by
  have hx := mul_nonneg (hv.pos r hr) (hp.pos s hs)
  have hd : 0 < |r-η*s| := by
    rw [abs_pos,sub_ne_zero]
    rcases he with h|h
    · exact (h.trans_lt hr).ne'
    exact h.ne
  have hh := cap_ge hv hp ((div_nonneg hx (by positivity)).trans hc) ht hu hr hs
  have hj : Mixed.tensor v p (Mixed.cubic 0) (r,s) ≤ H (r,s) := by
    simp only [Mixed.tensor,Mixed.cubic,add_zero,mul_one_div]
    exact (div_le_div_of_nonneg_left hx (by positivity)
      (pow_le_pow_left₀ hd.le (same_geometry ha hr hs) 3)).trans hc
  have hm : v r*p s/(r*s*(r+s)) ≤ pairCap v p H τ (r,s) := by
    have hk := split_point hv hp ht hu le_rfl hr hs
    rw [add_zero] at hk
    exact hk.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hj
      (by positivity : 0 ≤ 4/τ^2)) le_rfl) le_rfl)
  refine (mul_le_mul_of_nonneg_left (same_bound ha hr hs he) hx).trans ?_
  linear_combination hc + hh + 3*hm

end DeGregorio.Local

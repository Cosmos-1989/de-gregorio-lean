module
public import DeGregorio.ExteriorTail
public import DeGregorio.NearSourceCost

/-! # Paying for all the distant copies by one weighted mass product -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Material Moment Ray


def tailFee (C : ℝ) := 12*C*√(8*π)

theorem tailFee_nn {C : ℝ} (hc : 1 ≤ C) : 0 ≤ tailFee C := by
  have := zero_lt_one.trans_le hc
  unfold tailFee
  positivity

namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε η : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem product_cost :
    3*(4*C*L R*√V)*√(8*π)*mass f ≤ tailFee C * Z := by
  have ht := Closure.one_log h.one
  have hm := mass_pos f
  have hl := le_mul_of_one_le_right (zero_le_one.trans ht) ht
  rw [← sq] at hl
  have he := (Closure.error_product h.one h.family.signal h.cost).trans h.allow_err
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hm.le) (sqrt_nonneg V)
  refine le_trans (b := tailFee C * (L R * mass f * √V)) ?_
    (mul_le_mul_of_nonneg_left (hp.trans he) (tailFee_nn h.high))
  unfold tailFee
  exact le_of_eq (by ring)

theorem far_point (he : direction ε) (ha : direction η) (i : ι) {r s : ℝ}
    (hr : 0 < r) (hs : 8*π < s) :
    d.charge g ε i η (r,s) ≤ 2 * tailCap (d.ray g ε i) (oriented (ε*η) f (d.mid i)) (r,s) := by
  have hv := (h.family.compact ε he i).bounds (by positivity)
  have hn := hv.pos r hr
  by_cases hh : d.ray g ε i r = 0
  · simp only [Division.charge,hh,zero_mul]
    exact mul_nonneg two_pos.le (tail_nn hv _ _)
  have hr' := (d.ray_ne hh).2.trans (d.lengths ε i).2
  have hs' : 2*r ≤ s := by linarith only [hr',hs,pi_pos]
  have hp : π < s := by linarith only [hs,pi_pos]
  have hq : 0 < s := pi_pos.trans hp
  have ho : r ∈ Ioc 0 (8*π) := ⟨hr,by linarith only [hr',pi_pos]⟩
  simp only [tailCap,quotientCut,weightCut,indicator_of_mem ho,
    indicator_of_mem (mem_Ioi.mpr hp),Hardy.weight,Division.charge]
  refine (mul_le_mul_of_nonneg_left (same_far ha hr hs')
    (mul_nonneg hn (d.outside_nn ..))).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (d.outside_bound he ha f E i s) hn)
    (by positivity : 0 ≤ 2/(r*s^2))).trans_eq ?_
  ring

theorem far_cap (he : direction ε) (ha : direction η) (i : ι) :
    ∃ H, Integrable H quadrant ∧ (∫ q, H q ∂quadrant) ≤ tailFee C * Z ∧
      ∀ r s : ℝ, 0 < r → 0 < s → 0 ≤ H (r,s) ∧
        (8*π < s → d.charge g ε i η (r,s) ≤ 2*H (r,s)) := by
  have hv := (h.family.compact ε he i).bounds (by positivity)
  obtain ⟨hi,hu⟩ := tail_integral hv (oriented_data (product_dir he ha) h.smooth (d.mid i))
  rw [Hardy.mass_eq h.smooth (product_dir he ha)] at hu
  exact ⟨_,hi,hu.trans h.product_cost,fun _ _ hr _ =>
    ⟨tail_nn hv _ _,h.far_point he ha i hr⟩⟩

end Slice
end DeGregorio.Local

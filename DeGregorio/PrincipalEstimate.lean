module
public import DeGregorio.FarSourceCost

/-! # The lower bound for the retained work, summed over both exterior half-lines -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Material Moment Ray


def exteriorCost (C : ℝ) := 4 * fee C + 2 * tailFee C

theorem exterior_nonneg {C : ℝ} (h : 1 ≤ C) : 0 ≤ exteriorCost C :=
  add_nonneg (mul_nonneg (by norm_num) (fee_nn C)) (mul_nonneg two_pos.le (tailFee_nn h))

namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε η : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem paid_charge (he : direction ε) (ha : direction η) (i : ι) :
    Majorized (d.charge g ε i η) (exteriorCost C * Z) := by
  obtain ⟨H,hi,hu,hh⟩ := h.near_cap he ha i
  obtain ⟨T,hj,hv,ht⟩ := h.far_cap he ha i
  have hi' := hi.const_mul (4:ℝ)
  have hj' := hj.const_mul (2:ℝ)
  refine ⟨fun q => 4*H q + 2*T q,hi'.add hj',?_,?_⟩
  · rw [integral_add hi' hj',integral_const_mul,integral_const_mul,exteriorCost]
    linear_combination 4*hu + 2*hv
  intro r s hr hs
  obtain ⟨hn,hc⟩ := hh r s hr hs
  obtain ⟨hm,hd⟩ := ht r s hr hs
  rcases le_or_gt s (8*π) with ha'|ha'
  · exact (hc ha').trans (le_add_of_nonneg_right (mul_nonneg two_pos.le hm))
  exact (hd ha').trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) hn))

end Slice

theorem principal_estimate : PrincipalEstimate := by
  intro C hc
  refine ⟨4*exteriorCost C,mul_nonneg (by norm_num) (exterior_nonneg hc),?_⟩
  intro ι _ d f u E G c S K₀ K₁ W R A V h ε he i
  rw [mul_assoc 4]
  exact h.work_lower he i (h.paid_charge he left i) (h.paid_charge he right i)

end DeGregorio.Local

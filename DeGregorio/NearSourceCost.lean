module
public import DeGregorio.PairCap
public import DeGregorio.ExteriorSeparation

/-! # The near same-sign sources on the two sides of an observation ray -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Material Fisher Ray


namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε η : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem near_cap (he : direction ε) (ha : direction η) (i : ι) :
    ∃ H, Integrable H quadrant ∧ (∫ q, H q ∂quadrant) ≤ fee C * Z ∧
      ∀ r s : ℝ, 0 < r → 0 < s → 0 ≤ H (r,s) ∧
        (s ≤ 8*π → d.charge g ε i η (r,s) ≤ 4*H (r,s)) := by
  let v := d.ray g ε i
  let p := d.nearSource g ε i η
  let F := d.shifted G ε i η
  let τ := R^(-(1/1000):ℝ)
  have hv := h.family.compact ε he i
  have hp := h.near_compact he ha i
  have ht := zero_lt_one.trans_le length_ge
  obtain ⟨ht₁,ht₂,h₁,h₂⟩ := Scale.terminal_parameters h.one length_ge
  have hi : Integrable F quadrant ∧ (∫ q, F q ∂quadrant) ≤ 2*A :=
    h.sep.translated_bound _ _ he (product_dir he ha)
  obtain ⟨hj,he'⟩ := pair_cap_int hv hp hi.1 hi.2 ht₁ h₁ h₂
  have hv' := hv.bounds ht
  have hp' := hp.bounds ht
  refine ⟨pairCap v p F τ,hj,he'.trans ?_,?_⟩
  · have hx := Scale.terminal_budget h.one length_ge h.family.signal 1 (4*C*L R) (2*A)
    rw [one_mul] at hx
    exact (hx.trans (applied_cost h.one h.paid h.family.signal C)).trans
      (mul_le_mul_of_nonneg_left h.allow_err (fee_nn C))
  intro r s hr hs
  have hn : 0 ≤ F (r,s) := h.sep.nn _
  have hq := hn.trans (cap_ge hv' hp' hn ht₁ ht₂ hr hs)
  refine ⟨hq,fun hu => ?_⟩
  have hh : p s = d.outside g ε i η s := by
    simp only [p,Division.nearSource,min_eq_left hu]
  change v r * d.outside g ε i η s * sameKernel η r s ≤ _
  rw [← hh]
  by_cases hnv : v r = 0
  · rw [hnv,zero_mul,zero_mul]
    exact mul_nonneg (by norm_num) hq
  by_cases hnp : d.outside g ε i η s = 0
  · rw [hh,hnp,mul_zero,zero_mul]
    exact mul_nonneg (by norm_num) hq
  refine cap_point hv' hp' ht₁ ht₂ hr hs ha (d.beyond hnv hnp) ?_
  exact (congrArg (fun x => v r * x / |r-η*s|^3) hh).trans_le
    (h.sep.outside_le he ha hs hu hnv hnp)

end Slice
end DeGregorio.Local

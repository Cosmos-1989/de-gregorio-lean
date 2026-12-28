module
public import DeGregorio.ActionSplit

/-! # Reduction to the action of the retained portion of the field -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Material Moment Line


namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem core_action (he : direction ε) (i : ι) :
    IntegrableOn (d.sourceAction g g ε i) (Ioi 0) ∧
    2 * (∫ r in Ioi (0:ℝ), d.sourceAction g g ε i r) ≤
      d.workAt g u ε i + 2*discardCost S W*Z := by
  obtain ⟨hi,hv⟩ := h.full_action he i
  have hh := h.discarded_work he i
  rw [h.source_sub he i]
  refine ⟨hi.integrable.sub hh.int.integrable,?_⟩
  have hx : IntegrableOn (d.sourceAction g (rest f E) ε i) (Ioi 0) := hh.int
  simp only
  rw [integral_sub hi hx]
  have hn := mul_le_mul_of_nonneg_left h.allow (discard_nn h.funds.data.S_nonneg h.cover)
  have hl : -(discardCost S W*(Y*L Y)) ≤
      ∫ r in Ioi (0:ℝ), d.sourceAction g (rest f E) ε i r := hh.lower
  linarith only [hv,hn,hl]

end Slice

def PrincipalEstimate : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ Q : ℝ, 0 ≤ Q ∧
    ∀ {ι : Type} [Fintype ι] {d : Division ι} {f u E G c S K₀ K₁ W R A V},
      Slice d f u E G c S K₀ K₁ W R C A V →
      ∀ ε, direction ε → ∀ i, d.reward (core f E) ε i ≤
        2 * (∫ r in Ioi (0:ℝ), d.sourceAction (core f E) (core f E) ε i r) +
        Q * allowance (level f c K₀ K₁) R A V

theorem source_of_principal (he : PrincipalEstimate) : SourceEstimate := by
  intro S W C hs hw hc
  obtain ⟨Q,hq,hh⟩ := he C hc
  refine ⟨1,Q+2*discardCost S W,add_nonneg hq
    (mul_nonneg two_pos.le (discard_nn hs hw)),?_⟩
  intro ι _ d f u E G c K₀ K₁ R A V h _ ε hε i
  linarith only [hh h ε hε i,(h.core_action hε i).2]

theorem regularity_of_principal (he : PrincipalEstimate) : GlobalRegularity :=
  regularity_of_estimates ordered_estimate (source_of_principal he)

end DeGregorio.Local

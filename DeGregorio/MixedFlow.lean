module
public import DeGregorio.RealizedFamily

/-! # Uniform comparison on the final interval with a time-integrable error -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher Material Crossing Mixed


namespace Division
variable {ι : Type*} [Fintype ι] (d : Division ι) (g : ℝ → ℝ)

def mixedExcess := rectangular d.center (d.ray g (-1)) (d.ray g 1) -
  99/100 * (localD (d.ray g (-1)) + localD (d.ray g 1))

end Division

variable {w u X : Field} {T c K₀ K₁ a t r : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "J" => exceptional w X T
local notation "R" => scaleAt w X c K₀ K₁
variable (p : Cycle (w 0) (exceptional w X T) a) {V : ℝ → ℝ}

include b

theorem comparison_flow :
    ∃ V : ℝ → ℝ, Controls w X T c K₀ K₁ p.up V ∧
    ∃ C : ℝ, 1 ≤ C ∧
    Closure.Across R T (fun r s => Closure.error r (Closure.combined w X p.active s) (V s)) ∧
    ∀ t, ∀ ht : t ∈ Ico 0 T, ∀ s, ∀ hs : s ∈ Icc 0 t,
      let d := p.moved (time_frame b (show s ∈ Ico 0 T from ⟨hs.1,hs.2.trans_lt ht.2⟩))
      d.mixedExcess (core (w s) (X s '' J)) ≤
        C * Closure.error (R t) (Closure.combined w X p.active s) (V s) := by
  obtain ⟨V,hv,hg⟩ := Closure.payment b p.active_kind (center_kind p)
  obtain ⟨C,hc,hh⟩ := realized b p hv
  let K := multiplicity (Fintype.card p.Index) * fee C
  refine ⟨V,hv,max 1 K,le_max_left ..,hg,?_⟩
  intro t ht s hs d
  have h₁ : s ∈ Ico 0 T := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have h₂ := hh s h₁ (R t) (running_dominates (b.compact_interval ht).1 hs)
  have hn := Closure.error_le_left (Closure.large b ht) h₂.signal
    (Closure.combined w X p.active s)
  have hp := one_le_mul_of_one_le_of_one_le (Closure.coarse_one (Closure.large b ht)) h₂.cost
  exact h₂.absorbed.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans
    (hp.trans hn)))

end DeGregorio.Local

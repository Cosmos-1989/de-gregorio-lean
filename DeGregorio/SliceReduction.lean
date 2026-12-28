module
public import DeGregorio.SpatialSlice

/-! # The two spatial estimates needed for arbitrary zero sets -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Material Fisher Crossing


variable {w u X : Field} {T c K₀ K₁ a t r : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "J" => exceptional w X T
variable (p : Cycle (w 0) (exceptional w X T) a) {V : ℝ → ℝ}

local notation "Y" => current w X c K₀ K₁

include b

theorem actual_flux (ht : t ∈ Ico 0 T) :
    rootSum (w t) (X t c) (deriv (u t)) ≤ slopes (w 0) c * (48*Y t) := by
  obtain ⟨q⟩ := b.before.segment t ht
  have hc := constants b q
  have hh := flux_control q.regular hc.1 b.big hc.2
    (q.levels_eq c K₀ K₁ (right_mem_Icc.mpr ht.1)).le
  rw [← q.w_end,← q.x_end,← q.u_end,← q.w₀]
  exact hh

theorem actual_slice (hv : Controls w X T c K₀ K₁ p.up V) :
    ∃ W C, 1 ≤ W ∧ 1 ≤ C ∧
      ∀ t, ∀ ht : t ∈ Ico 0 T, ∀ r, Y t ≤ r →
      Slice (p.moved (time_frame b ht)) (w t) (u t) (X t '' J)
        (majorant2 (w t) (X t) p.active) (X t c) (supNorm (deriv (w 0))) K₀ K₁
          W r C (Closure.combined w X p.active t) (V t) := by
  obtain ⟨W,hw,ho⟩ := omitted_cap b p
  obtain ⟨C,hc,hm⟩ := ray_gain b p hv
  refine ⟨W,C,hw,hc,fun t ht r hr =>
    ⟨p.realize (time_frame b ht),((time_frame b ht).roots a).mpr (start_zero p),
      b.before.u_data ht,?_,b.level_at ht,hw,ho t ht,hr,hc,
      hm t ht r hr,hv.level t ht,le_add_of_nonneg_left (activity_nn ..),majorant_geometry b p ht⟩⟩
  obtain ⟨q⟩ := b.before.segment t ht
  rw [← q.w_end,← q.u_end]
  exact q.regular.final.strain.self_of_nhds

omit b

def OrderedEstimate : Prop :=
  ∀ K W : ℝ, 1 ≤ K → 1 ≤ W → ∃ P : ℝ, 0 ≤ P ∧
    ∀ {ι : Type} [Fintype ι] {d : Division ι} {f u E G c S K₀ r C A V},
      Slice d f u E G c S K₀ K W r C A V →
      interaction f ≤ d.ordered (core f E) + P * allowance (level f c K₀ K) r A V

def SourceEstimate : Prop :=
  ∀ S W C : ℝ, 0 ≤ S → 1 ≤ W → 1 ≤ C → ∃ H Q : ℝ, 0 ≤ Q ∧
    ∀ {ι : Type} [Fintype ι] {d : Division ι} {f u E G c K₀ K₁ R A V},
      Slice d f u E G c S K₀ K₁ W R C A V → H ≤ R →
      ∀ ε, Moment.direction ε → ∀ i, d.reward (core f E) ε i ≤
        d.workAt (core f E) u ε i + Q * allowance (level f c K₀ K₁) R A V

theorem regularity_of_estimates (ho : OrderedEstimate) (hs : SourceEstimate) :
    GlobalRegularity := by
  apply regularity_of_spatial
  intro w u X T c K₀ K₁ a b p V hv
  obtain ⟨W,C,hw,hc,h⟩ := actual_slice b p hv
  have hk := k_one (b.level_at (left_mem_Ico.mpr b.before.pos))
  obtain ⟨P,hp,hi⟩ := ho _ _ hk hw
  have hz := sup_nonneg b.datum.derivative
  obtain ⟨H,Q,hq,hv'⟩ := hs _ _ _ hz hw hc
  have hn := totalCost_nn (Fintype.card p.Index) C hz (slopes_nn (w 0) c) hp hq
  refine ⟨H,_,_,hn,hn,fun t ht r hr hl => ?_⟩
  have g := h t ht r hl
  rw [← mul_add]
  exact spatial_sum g.assigned g.funds.data g.velo g.strain g.funds.one g.prices
    (actual_flux b ht) (slopes_nn ..) g.family (hi g) (hv' g hr)

end DeGregorio.Local

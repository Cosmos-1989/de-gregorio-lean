module
public import DeGregorio.RayMajorant

/-! # Closing the improved interaction bound without a signal hypothesis -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {w u X : Field} {T c K₀ K₁ W t : ℝ} {Z A : Finset ℝ}
    (b : Restart w u X T c K₀ K₁)

include b

theorem improved_activity :
    ActiveEstimate w X T (scaleAt w X c K₀ K₁) fineSize := by
  intro i hi
  have he : ∀ z ∈ ({i} : Finset ℝ), z ∈ centers (w 0) (exceptional w X T) := by
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    exact Or.inr hi
  obtain ⟨V,hv,H,B,ha,hb,hv'⟩ := common_signal b he rough_scale (rough_estimate b)
  obtain ⟨D,C,_,hc,hd⟩ := b.fine hi hb
  refine ⟨max H D,C,ha.trans (le_max_left _ _),hc,fun t ht hr => ?_⟩
  have hm : Icc 0 t ⊆ Ico 0 T := fun _ hs => ⟨hs.1,hs.2.trans_lt ht.2⟩
  exact hd t ht ((le_max_right _ _).trans hr) V (hv.cont t ht)
    (fun s hs => hv.level s (hm hs))
    (fun s hs => hv.rays i (Finset.mem_singleton_self _) s (hm hs))
    (hv' t ht ((le_max_left _ _).trans hr)).2

theorem final_signal (he : ∀ i ∈ Z, i ∈ centers (w 0) (exceptional w X T)) :
    ∃ V, Controls w X T c K₀ K₁ Z V ∧
      Estimate (scaleAt w X c K₀ K₁) T V finalSize :=
  common_signal b he final_scale (fun i hi => (improved_activity b i hi).increase fine_le_final)

theorem sublinear_sum (ha : ∀ i ∈ A, i ∈ exceptional w X T) :
    Estimate (scaleAt w X c K₀ K₁) T (activity w X A) fineSize :=
  (improved_activity b).total ha

end DeGregorio.Crossing

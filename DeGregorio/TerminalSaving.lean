module
public import DeGregorio.OpenScale
public import DeGregorio.CriticalGrowth

/-! # Sufficiency of the large-level estimate for global regularity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Fisher Sobolev


variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)

theorem Restart.bounded (h : Saved (scaleAt w X c K₀ K₁) T)
    (b : Restart w u X T c K₀ K₁) : ∃ M, ∀ t ∈ Ico 0 T, norm3 (w t) ≤ M := by
  obtain ⟨B,hB⟩ := h.bounded (fun _ ht => (b.compact_interval ht).2.1)
    (fun _ ht => (b.current_le ht).1.trans (b.current_le ht).2)
  exact ⟨exp B,fun t ht => (b.norm_at ht).trans (exp_le_exp.mpr (hB t ht))⟩

theorem Critical.escapes (h : Critical w u X T) (b : Restart w u X T c K₀ K₁) (A : ℝ) :
    ∃ s ∈ Ico 0 T, A < scaleAt w X c K₀ K₁ s := by
  obtain ⟨s,hs,he⟩ := h.unbounded (exp A^2)
  refine ⟨s,hs,?_⟩
  by_contra! hv
  have hu := (b.norm_at hs).trans (exp_le_exp.mpr hv)
  exact he.not_ge ((norm_sq _).symm.le.trans (pow_le_pow_left₀ (norm3_nonneg (w s)) hu 2))

theorem Critical.no_saving (h : Critical w u X T) (b : Restart w u X T c K₀ K₁) :
    ¬ Saved (scaleAt w X c K₀ K₁) T := by
  intro hs
  obtain ⟨A,hA⟩ := hs.bounded (fun _ ht => (b.compact_interval ht).2.1)
    (fun _ ht => (b.current_le ht).1.trans (b.current_le ht).2)
  obtain ⟨s,ht,hb⟩ := h.escapes b A
  exact hb.not_ge (hA s ht)

theorem Critical.restart (h : Critical w u X T) :
    ∃ c ∈ exceptional w X T, ∃ K₀ K₁, Restart w u X T c K₀ K₁ := by
  obtain ⟨z,hz⟩ := h.has_exceptional
  exact ⟨z,hz,exp 1,coefficient (w 0) z (supNorm (deriv (w 0))),h.toBefore,h.short,
    (h.toBefore.isolated h.short hz).1,le_rfl,le_rfl⟩

theorem regularity_of_saving
    (hs : ∀ w u X T c K₀ K₁, Critical w u X T → c ∈ exceptional w X T →
      Restart w u X T c K₀ K₁ → Saved (scaleAt w X c K₀ K₁) T) :
    GlobalRegularity := by
  by_contra hf
  obtain ⟨w,u,X,T,h⟩ := critical_of_failure hf
  obtain ⟨c,hc,K₀,K₁,b⟩ := h.restart
  exact h.no_saving b (hs w u X T c K₀ K₁ h hc b)

end DeGregorio

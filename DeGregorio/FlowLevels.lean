module
public import DeGregorio.FlowArcs
public import DeGregorio.BudgetEstimate

/-! # A single choice of coefficients on the entire flow interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.RegularFlow
open Fisher

variable {w u X : Field} {T c S K₀ K₁ : ℝ} (h : RegularFlow w u X T)
include h

theorem profile_final : SmoothDatum (w T) := ⟨h.final.hw.space T,h.final.pw T⟩

theorem profile_initial : SmoothDatum (w 0) := ⟨h.final.hw.space 0,h.final.pw 0⟩

theorem slopes_control (hs : ∀ x, w 0 x = 0 → |deriv (w 0) x| ≤ S) :
    ∀ y, w T y = 0 → |deriv (w T) y| ≤ S := by
  intro y hy
  obtain ⟨x,rfl⟩ := h.onto y
  have hz := (h.zero_iff x).mp hy
  rw [h.root_slope hz]
  exact hs x hz

theorem conserved_coefficient (c S : ℝ) :
    coefficient (w T) (X T c) S = coefficient (w 0) c S := by
  rw [coefficient,coefficient,h.conserved_charge]

theorem levels (hc : w 0 c = 0) (hs : ∀ x, w 0 x = 0 → |deriv (w 0) x| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient (w 0) c S ≤ K₁) :
    LevelBounds (w T) (X T c) S K₀ K₁ :=
  level_data h.profile_final.1 h.profile_final.2 ((h.zero_iff c).mpr hc)
    (h.slopes_control hs) hk ((h.conserved_coefficient _ _).le.trans ht)

theorem uniform_levels (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁) :
    ∀ t ∈ Icc 0 T, LevelBounds (w t) (X t c) (supNorm (deriv (w 0))) K₀ K₁ := by
  have hg := h.profile_initial.derivative
  exact fun t ht' => (h.shrink ht').levels hc
    (fun x _ => supNorm_bound hg.1.continuous hg.2 x) hk ht

end DeGregorio.RegularFlow

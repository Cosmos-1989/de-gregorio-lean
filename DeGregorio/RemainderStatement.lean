module
public import DeGregorio.LocalClosure

/-! # The two integrated inputs to the localized differential inequality -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


theorem remainder_integral (ρ F G : ℝ → ℝ) {T : ℝ}
    (hf : ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
      IntervalIntegrable F volume 0 t ∧
      (∫ s in (0:ℝ)..t, F s) ≤ B*(ρ t^(134/135:ℝ)*(1+log (ρ t))^50))
    (hg : ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
      IntervalIntegrable G volume 0 t ∧
      (∫ s in (0:ℝ)..t, G s) ≤ B*(ρ t*(1+log (ρ t))^50)) :
    let E := fun r s => r^(2/1000:ℝ)*(1+log r)^8*F s +
      r^(-(1/2000):ℝ)*(1+log r)^8*G s
    ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ ρ t →
      IntervalIntegrable (E (ρ t)) volume 0 t ∧
      (∫ s in (0:ℝ)..t, E (ρ t) s) ≤ B*(ρ t^(1999/2000:ℝ)*(1+log (ρ t))^100) := by
  exact integral_error (ρ:=ρ) (F:=F) (G:=G) hf hg

end DeGregorio.Closure

module
public import DeGregorio.CompatibleFlow

/-! # Existence, Jacobian and uniqueness of the characteristic lift -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics

open scoped ContDiff NNReal

theorem characteristic_lift (u : ℝ → ℝ → ℝ)
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ X : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (Function.uncurry X) ∧ (∀ a, X 0 a = a) ∧
      (∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ a, deriv (fun r => X r a) s = u s (X s a)) ∧
      (∀ t ∈ Icc 0 T, ∀ a, deriv (X t) a =
        exp (∫ s in (0:ℝ)..t, deriv (u s) (X s a))) ∧
      ∀ a (Y : ℝ → ℝ), Y 0 = a → (∀ s ∈ Icc 0 T, HasDerivAt Y (u s (Y s)) s) →
        ∀ t ∈ Icc 0 T, Y t = X t a := by
  obtain ⟨X,hx,h₀,he⟩ := smooth_flow (u:=u) hu pu hT
  have h : Smooth u := hu
  refine ⟨X,hx,h₀,he,?_,?_⟩
  · intro t ht a
    have hc : Continuous (fun s => dx u s (X s a)) :=
      (ContDiff.continuous h.space_smooth).comp (continuous_id.prodMk (hx.time a).continuous)
    have d := Flow.stretching (f:=fun s => dx X s a) ht.1 hc (fun s hs =>
      Flow.jacobian_deriv hx h s a (he s (Icc_subset_Icc_right ht.2 hs)).self_of_nhds)
    have b : dx X 0 a = 1 := by
      rw [dx,show X 0 = fun x => x from funext h₀]
      exact (hasDerivAt_id' a).deriv
    rw [b,one_mul] at d
    exact d
  intro a Y hY d t ht
  apply trajectory_unique (x:=Y) (y:=fun s => X s a) ht.1 h pu (hY.trans (h₀ a).symm)
    (fun s hs => d s (Icc_subset_Icc_right ht.2 hs))
  intro s hs
  rw [← (he s (Icc_subset_Icc_right ht.2 hs)).self_of_nhds a]
  exact hx.time_deriv s a

end DeGregorio.Characteristics

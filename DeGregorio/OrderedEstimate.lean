module
public import DeGregorio.TransportDissipation

/-! # The ordered interaction of Lemma 5.1 -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace DeGregorio.Flux

theorem interior_dissipation (f Q : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hc : Continuous Q) (hq : Function.Periodic Q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (Q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k) :
    let W := fun x r : ℝ =>
      (Q x + Q (x+r) - 2/r * (∫ b in x..x+r, Q b)) *
        (max (f x) 0 * max (-f (x+r)) 0) / r^4
    Ray.dissipation f ≠ ⊤ ∧
    Integrable (Function.uncurry W)
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), W x r) + π⁻¹ * (Ray.dissipation f).toReal ≤ 0 := by
  obtain ⟨B,h⟩ := profile_of_smooth (f := f) ⟨hf,hp⟩
  obtain ⟨P,t⟩ := test_of_smooth (g := f) ⟨hf,hp⟩
  have he : Q = Line.periodicH f := t.identify hc hq hh
  subst Q
  obtain ⟨hi,hb⟩ := h.dissipative t
  refine ⟨hi,h.product t.periodicH_half,?_⟩
  rw [← h.interior_order t.periodicH_half le_rfl] at hb
  exact hb

theorem ordered_dissipation (v u w : ℝ → ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pv : ∀ τ, Function.Periodic (v τ) (2*π)) (pu : ∀ τ, Function.Periodic (u τ) (2*π))
    (hd : ∀ τ ∈ Icc s t, ∀ x, deriv (fun z => v z x) τ + u τ x * deriv (v τ) x =
      deriv (u τ) x * v τ x) (hw : ∀ τ ∈ Ioo s t, Continuous (w τ))
    (hq : ∀ τ ∈ Ioo s t, ∀ k : ℤ,
      AddCircle.fourierCoeffOn two_pi_pos (fun x => (↑(deriv (u τ) x) : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w τ x : ℂ)) k) :
    let γ := fun τ a : ℝ => if a ∈ Ico 0 (2*π) ∧ v τ a = 0 then max (-deriv (v τ) a) 0 else 0
    let W := fun τ (Q : ℝ → ℝ) (x r : ℝ) =>
      (Q x + Q (x+r) - 2/r * (∫ b in x..x+r, Q b)) *
        (max (v τ x) 0 * max (-v τ (x+r)) 0) / r^4
    ∃ E : ℝ → ℝ, (∀ τ ∈ Icc s t, Summable (fun a => γ τ a ^ 2) ∧
      Tendsto (fun η => (∫ x in (0:ℝ)..2*π, max (v τ x) 0 *
        ∫ r in Ioi η, max (-v τ (x+r)) 0 / r^4) -
        ((∑' a, γ τ a ^ 2)/6) * log (1/η)) (𝓝[>] 0) (𝓝 (E τ))) ∧
      ∀ τ ∈ Ioo s t, ∃ Q : ℝ → ℝ, Continuous Q ∧ Function.Periodic Q (2*π) ∧
        (∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (Q x : ℂ)) k =
          (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
            AddCircle.fourierCoeffOn two_pi_pos (fun x => (↑(w τ x-v τ x) : ℂ)) k) ∧
        Integrable (Function.uncurry (W τ Q))
          ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
        Summable (fun a => deriv (u τ) a * γ τ a ^ 2) ∧ Ray.dissipation (v τ) ≠ ⊤ ∧
        DifferentiableAt ℝ E τ ∧ deriv E τ + 2/π * (Ray.dissipation (v τ)).toReal ≤
          (∑' a, deriv (u τ) a * γ τ a ^ 2)/6 +
          2 * (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), W τ Q x r) := by
  have h : Transport v u s t := ⟨hv,hu,pv,pu,by rw [uIcc_of_le hst]; exact hd⟩
  refine ⟨fun z => energy (v z),fun τ _ => ?_,fun τ hτ =>
    ⟨fun x => deriv (u τ) x - Line.periodicH (v τ) x, h.dissipation_bound hτ (hw τ hτ) (hq τ hτ)⟩⟩
  obtain ⟨_,p⟩ := profile_of_smooth (f := v τ) ⟨h.scalar.space τ,pv τ⟩
  exact ⟨p.squared,p.energy_limit⟩

end DeGregorio.Flux

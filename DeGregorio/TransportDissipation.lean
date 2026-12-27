module
public import DeGregorio.Dissipation

/-!
# The differential inequality for transport with an independent source

The transported scalar v need not be the scalar w generating the
strain. The correction is the Hilbert transform of w-v. Only the
interior term is split. The flux at every crossing still uses the
full strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace DeGregorio.Flux
open Line

theorem error_estimate {v u w : ℝ → ℝ} (hv : SmoothDatum v) (hu : SmoothDatum u)
    (hw : Continuous w) (hq : Hilbert w (deriv u)) :
    let Q := fun x => deriv u x - periodicH v x
    Continuous Q ∧ Function.Periodic Q (2*π) ∧ Hilbert (fun x => w x - v x) Q ∧
    Integrable (Function.uncurry (density v Q)) (periodMeasure.prod Ray.ray) ∧
    Summable (coefficient v (deriv u)) ∧ Ray.dissipation v ≠ ⊤ ∧
    rate v u + 2/π * (Ray.dissipation v).toReal ≤ mainTerm v (deriv u) +
      2 * (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), density v Q x r) := by
  obtain ⟨B,p⟩ := profile_of_smooth hv
  obtain ⟨P,t⟩ := test_of_smooth hv
  obtain ⟨K,d⟩ := test_of_smooth hu.derivative
  have he := d.half.sub t.periodicH_half
  have hh := hq.sub t.periodicH_hilbert hw hu.derivative.1.continuous t.cont t.periodicH_cont
  have ha := p.interior_order he (a := 0) le_rfl
  refine ⟨he.cont,d.periodic.sub t.periodicH_periodic,hh,p.product he,p.coefficients d,?_⟩
  rw [ha]
  exact p.ordered_rate t d

theorem Transport.dissipation_bound {v u : Field} {s t τ : ℝ} (h : Transport v u s t)
    (hτ : τ ∈ Ioo s t) {w : ℝ → ℝ} (hw : Continuous w) (hq : Hilbert w (deriv (u τ))) :
    let Q := fun x => deriv (u τ) x - periodicH (v τ) x
    let E := fun z => energy (v z)
    Continuous Q ∧ Function.Periodic Q (2*π) ∧ Hilbert (fun x => w x - v τ x) Q ∧
    Integrable (Function.uncurry (density (v τ) Q)) (periodMeasure.prod Ray.ray) ∧
    Summable (coefficient (v τ) (deriv (u τ))) ∧ Ray.dissipation (v τ) ≠ ⊤ ∧
    DifferentiableAt ℝ E τ ∧
    deriv E τ + 2/π * (Ray.dissipation (v τ)).toReal ≤ mainTerm (v τ) (deriv (u τ)) +
      2 * (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), density (v τ) Q x r) := by
  have hd := h.energy_deriv hτ
  obtain ⟨hc,hp,he,hi,hs,hf,hb⟩ := error_estimate (v := v τ) (u := u τ)
    ⟨h.scalar.space _,h.per _⟩ ⟨h.vel.space _,h.uper _⟩ hw hq
  exact ⟨hc,hp,he,hi,hs,hf,hd.differentiableAt,by rw [hd.deriv]; exact hb⟩

end DeGregorio.Flux

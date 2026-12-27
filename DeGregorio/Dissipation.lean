module
public import DeGregorio.IncomingOutgoing
public import DeGregorio.OrderedDerivative

/-!
# Dissipation of ordered pairs

The incoming and outgoing integrals are finite separately. Their
sum has the required sign with the Fourier normalization of the
equation. This step is independent of transport.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Flux
open Line

theorem Half.sub {Q R : ℝ → ℝ} {P K : ℝ} (h : Half Q P) (k : Half R K) :
    Half (fun x => Q x - R x) (P+K) := by
  refine ⟨h.cont.sub k.cont,add_nonneg h.nonneg k.nonneg,
    fun x => (abs_sub _ _).trans (add_le_add (h.bound x) (k.bound x)),fun x y he => ?_⟩
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h.modulus x y he) (k.modulus x y he))

theorem inner_sub {f Q R : ℝ → ℝ} (hc : Continuous f) (hq : Continuous Q)
    (hr : Continuous R) (r : ℝ) :
    inner f (fun x => Q x - R x) r = inner f Q r - inner f R r := by
  have hi {g : ℝ → ℝ} (hg : Continuous g) :
      Integrable (fun x => density f g x r) periodMeasure :=
    (density_cont hc hg r).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold inner
  rw [← integral_sub (hi hq) (hi hr)]
  simp only [density,bracket_sub hq hr,sub_mul,sub_div]

namespace Profile
variable {f Q R : ℝ → ℝ} {B P K : ℝ} (h : Profile f B)
include h

theorem interior_sub (hq : Half Q P) (hr : Half R K) :
    interior f (fun x => Q x - R x) 0 = interior f Q 0 - interior f R 0 := by
  unfold interior
  rw [← integral_sub (h.inner_integrable hq) (h.inner_integrable hr)]
  exact integral_congr_ae (Eventually.of_forall (inner_sub h.diff.continuous hq.cont hr.cont))

theorem dissipative (p : Test f P) :
    Ray.dissipation f ≠ ⊤ ∧
      interior f (periodicH f) 0 + π⁻¹ * (Ray.dissipation f).toReal ≤ 0 := by
  obtain ⟨hl,he⟩ := p.incoming_cost h
  obtain ⟨hr,hg⟩ := p.outgoing_cost h
  change fromLeft f + fromRight f ≠ ⊤ ∧
    interior f (periodicH f) 0 + π⁻¹ * (fromLeft f + fromRight f).toReal ≤ 0
  refine ⟨ENNReal.add_ne_top.mpr ⟨hl,hr⟩,?_⟩
  rw [p.split_transform,h.interior_sub p.positive.periodicH_half p.negative.periodicH_half,
    ENNReal.toReal_add hl hr]
  apply le_of_mul_le_mul_left _ pi_pos
  rw [mul_zero,mul_add,mul_inv_cancel_left₀ pi_ne_zero]
  linarith only [he,hg]

theorem ordered_rate (p : Test f P) {u : ℝ → ℝ} (hu : Test (deriv u) K) :
    Ray.dissipation f ≠ ⊤ ∧
      rate f u + 2/π * (Ray.dissipation f).toReal ≤
        mainTerm f (deriv u) + 2 * interior f (fun x => deriv u x - periodicH f x) 0 := by
  obtain ⟨hi,he⟩ := h.dissipative p
  refine ⟨hi,?_⟩
  rw [rate,h.interior_sub hu.half p.periodicH_half,div_eq_mul_inv]
  linarith only [he]

end Profile
end DeGregorio.Flux

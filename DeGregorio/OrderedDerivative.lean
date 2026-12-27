module
public import DeGregorio.OrderedChange

/-!
# Differentiating the ordered finite part for a transported scalar

The density need not generate the velocity. In particular the formula
can be used before or after deleting selected sign arcs.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace DeGregorio.Flux

theorem Transport.energy_deriv {v u : Field} {s t τ : ℝ} (h : Transport v u s t)
    (hτ : τ ∈ Ioo s t) :
    HasDerivAt (fun z => energy (v z)) (rate (v τ) (u τ)) τ := by
  have hs : s ≤ t := (hτ.1.trans hτ.2).le
  have hh : Ioo s t ⊆ uIcc s t := by rw [uIcc_of_le hs]; exact Ioo_subset_Icc_self
  have hc := h.rate_continuous.mono hh
  have hi := h.rate_continuous.mono (uIcc_subset_uIcc_left (hh hτ))
  have hd := intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo τ hτ) (hc.continuousAt (isOpen_Ioo.mem_nhds hτ))
  refine (hd.add_const (energy (v s))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hτ] with z hz
  exact sub_eq_iff_eq_add.mp (h.restrict left_mem_uIcc (hh hz)).energy_change

theorem bracket_integral (f Q : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hc : Continuous Q) {P : ℝ}
    (hb : ∀ x, |Q x| ≤ P)
    (hh : ∀ x y, |x-y| ≤ 1 → |Q x - Q y| ≤ P * √|x-y|) :
    let D := fun x r : ℝ =>
      (Q x + Q (x+r) - 2/r * (∫ b in x..x+r, Q b)) *
        (max (f x) 0 * max (-f (x+r)) 0) / r^4
    Integrable (Function.uncurry D)
      ((volume.restrict (Ioc (0 : ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
    Tendsto (fun a => ∫ x in (0 : ℝ)..2*π, ∫ r in Ioi a, D x r) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi (0 : ℝ), D x r)) := by
  obtain ⟨B,h⟩ := profile_of_smooth (f := f) ⟨hf,hp⟩
  have hq : Half Q P := ⟨hc, (abs_nonneg _).trans (hb 0), hb, hh⟩
  refine ⟨h.product hq, ?_⟩
  change Tendsto (fun a => ∫ x in (0 : ℝ)..2*π, ∫ r in Ioi a, density f Q x r)
    (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi (0 : ℝ), density f Q x r))
  rw [h.interior_order hq le_rfl]
  exact (h.interior_limit hq).congr' (eventually_mem_nhdsWithin.mono
    (fun _ ha => (h.interior_order hq (le_of_lt ha)).symm))

theorem ordered_transport (v u : ℝ → ℝ → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hv : ContDiff ℝ ∞ (Function.uncurry v)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pv : ∀ τ, Function.Periodic (v τ) (2*π)) (pu : ∀ τ, Function.Periodic (u τ) (2*π))
    (hd : ∀ τ ∈ Icc s t, ∀ x, deriv (fun z => v z x) τ + u τ x * deriv (v τ) x =
      deriv (u τ) x * v τ x) :
    let γ := fun τ a : ℝ => if a ∈ Ico 0 (2*π) ∧ v τ a = 0 then max (-deriv (v τ) a) 0 else 0
    let q := fun τ => deriv (u τ)
    let D := fun τ x r : ℝ =>
      (q τ x + q τ (x+r) - 2/r * (∫ b in x..x+r, q τ b)) *
        (max (v τ x) 0 * max (-v τ (x+r)) 0) / r^4
    let L := (∑' a, γ s a ^ 2)/6
    let R := fun τ => 2 * (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi (0 : ℝ), D τ x r) +
      (∑' a, q τ a * γ τ a ^ 2)/6
    ∃ E : ℝ → ℝ, (∀ τ ∈ Icc s t, (∑' a, γ τ a ^ 2)/6 = L ∧
      Tendsto (fun η => (∫ x in (0 : ℝ)..2*π, max (v τ x) 0 *
        ∫ r in Ioi η, max (-v τ (x+r)) 0 / r^4) - L * log (1/η)) (𝓝[>] 0) (𝓝 (E τ))) ∧
      ContinuousOn R (Icc s t) ∧ E t - E s = (∫ τ in s..t, R τ) ∧
      ∀ τ ∈ Ioo s t, HasDerivAt E (R τ) τ := by
  have h : Transport v u s t := ⟨hv,hu,pv,pu,by rw [uIcc_of_le hst]; exact hd⟩
  obtain ⟨K,hK⟩ := h.envelope
  rw [uIcc_of_le hst] at hK
  intro γ q D L R
  have he (τ : ℝ) (hτ : τ ∈ Icc s t) : R τ = rate (v τ) (u τ) := by
    have hE := hK τ hτ
    change 2 * (∫ x in (0 : ℝ)..2*π, ∫ r in Ioi (0 : ℝ),
      density (v τ) (deriv (u τ)) x r) + mainTerm (v τ) (deriv (u τ)) = _
    rw [hE.scalar.interior_order hE.strain.half le_rfl]
    rfl
  refine ⟨fun τ => energy (v τ),fun τ hτ => ?_,?_,?_,fun τ hτ => ?_⟩
  · have hi := (h.restrict left_mem_uIcc
      (show τ ∈ uIcc s t by rwa [uIcc_of_le hst])).invariant
    have hl := (hK τ hτ).scalar.energy_limit
    rw [hi] at hl
    exact ⟨hi,hl⟩
  · have hc := h.rate_continuous
    rw [uIcc_of_le hst] at hc
    exact hc.congr he
  · exact h.energy_change.trans (intervalIntegral.integral_congr
      (fun τ hτ => (he τ (by rwa [uIcc_of_le hst] at hτ)).symm))
  · rw [he τ (Ioo_subset_Icc_self hτ)]
    exact h.energy_deriv hτ

end DeGregorio.Flux

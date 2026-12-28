module
public import DeGregorio.VelocitySmooth
public import DeGregorio.Main

/-! # The scalar equation and uniqueness without time regularity of the velocity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Operators

open scoped ContDiff

/-- Both operators preserve joint smoothness on arbitrary smooth periodic
families. The limit exists and has the prescribed multiplier, including at zero. -/
theorem smooth_operators (w : ℝ → ℝ → ℝ) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) :
    let H := fun (g : ℝ → ℝ) (x : ℝ) => π⁻¹ * limUnder atTop
      (fun b : ℝ => ∫ r in (0:ℝ)..b, (g (x-r) - g (x+r)) / r)
    let U := fun (g : ℝ → ℝ) (x : ℝ) =>
      (∫ y in (0:ℝ)..x, H g y) - (2*π)⁻¹ * ∫ z in (0:ℝ)..2*π, ∫ y in (0:ℝ)..z, H g y
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => H (w a.1) a.2) ∧
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => U (w a.1) a.2) ∧
    (∀ t x, Tendsto (fun b : ℝ => ∫ r in (0:ℝ)..b, (w t (x-r) - w t (x+r)) / r)
      atTop (𝓝 (π * H (w t) x))) ∧
    (∀ t, Function.Periodic (U (w t)) (2*π) ∧ (∫ x in (0:ℝ)..2*π, U (w t) x) = 0) ∧
    (∀ t x, HasDerivAt (U (w t)) (H (w t) x) x) ∧
    (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos (fun x => (H (w t) x : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) := by
  intro H U
  have hs : Smooth w := hw
  have h (t : ℝ) : SmoothDatum (w t) := ⟨hs.space t,pw t⟩
  refine ⟨smooth_strain hs pw,smooth_velocity hs pw,?_,
    fun t => ⟨velocity_periodic (h t),normalized (h t)⟩,
    fun t => velocity_deriv (h t),fun t => (slice hs pw t).2.2⟩
  intro t x
  obtain ⟨P,hP⟩ := Flux.test_of_smooth (h t)
  change Tendsto (fun b => Line.band (w t) b x) atTop (𝓝 (π * Line.periodicH (w t) x))
  rw [Line.periodicH,mul_inv_cancel_left₀ pi_ne_zero]
  exact hP.transform_limit x

/-- Theorem 1.1 with vorticity as the sole unknown. Uniqueness has no
hypothesis on a second field, on the zero set or on any a priori bound. -/
theorem vorticity_regularity (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let H := fun (g : ℝ → ℝ) (x : ℝ) => π⁻¹ * limUnder atTop
      (fun b : ℝ => ∫ r in (0:ℝ)..b, (g (x-r) - g (x+r)) / r)
    let U := fun (g : ℝ → ℝ) (x : ℝ) =>
      (∫ y in (0:ℝ)..x, H g y) - (2*π)⁻¹ * ∫ z in (0:ℝ)..2*π, ∫ y in (0:ℝ)..z, H g y
    let solves := fun w : ℝ → ℝ → ℝ =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧ (∀ t, Function.Periodic (w t) (2*π)) ∧ w 0 = f ∧
      ∀ t x, deriv (fun s => w s x) t + U (w t) x * deriv (w t) x = H (w t) x * w t x
    ∃ w, solves w ∧ (∀ v, solves v → v = w) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |H (w s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          (∀ j ∈ Finset.range 4, IntervalIntegrable
            (fun x => iteratedDeriv j (w s) x ^ 2) volume 0 (2*π)) ∧
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by
  intro H U solves
  obtain ⟨w,u,h,hu,hb⟩ := periodic_de_gregorio f ⟨hf,pf⟩
  have e := h.recover
  subst u
  refine ⟨w,solution_iff_scalar.mp h,fun v hv => ?_,fun T ht => ?_⟩
  · exact (hu v (flowVelocity v) (solution_iff_scalar.mpr hv)).1
  have b := hb T ht
  unfold StripBound at b
  rw [strain_eq h.vorticity h.w_periodic] at b
  obtain ⟨hq,C,hC⟩ := b
  refine ⟨hq,C,fun s hs => ⟨?_,hC s hs⟩⟩
  intro j _
  exact (((h.vorticity.jet j).space s).continuous.pow 2).intervalIntegrable _ _

/-- The uniqueness assertion also tests velocities which are only C¹ on
each space slice. No time regularity is imposed on them. -/
theorem classical_regularity (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let solves := fun (w u : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry w) ∧
      (∀ t, Differentiable ℝ (u t) ∧ Continuous (deriv (u t))) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      ∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x
    ∃ w u, solves w u ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ v r, solves v r → v = w ∧ r = u) ∧
      ∀ T : ℝ, 0 < T →
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        IntervalIntegrable Q volume (-T) T ∧ ∃ C : ℝ, ∀ s ∈ Icc (-T) T,
          √(∑ j ∈ Finset.range 4, ∫ x in (0:ℝ)..2*π, iteratedDeriv j (w s) x ^ 2) +
            (∫ t in -T..T, Q t) ≤ C := by
  intro solves
  obtain ⟨w,u,h,hv,hb⟩ := periodic_de_gregorio f ⟨hf,pf⟩
  refine ⟨w,u,⟨h.vorticity,fun t => ⟨(contDiff_infty_iff_deriv.mp (h.velocity.space t)).1,
    (h.velocity.space_smooth.space t).continuous⟩,h.w_periodic,h.u_periodic,
    h.initial,h.normalized,h.strain,h.equation⟩,h.velocity,?_,hb⟩
  rintro v r ⟨hw,hr,pw,pr,hi,hm,hq,he⟩
  exact hv v r (solution_of_slices hw pw hi (fun t => (hr t).1) (fun t => (hr t).2) pr hm hq he)

end DeGregorio

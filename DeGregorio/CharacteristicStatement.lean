module
public import DeGregorio.GlobalTransport

/-! # Global characteristics, conservation laws and the strain on finitely many paths -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Characteristics


open scoped ContDiff

theorem global_characteristics (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) :
    ∃ w u X Y : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry w) ∧ ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      (∀ t (n : ℤ), AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
      (∀ t x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x) ∧
      (∀ t, (∫ x in (0:ℝ)..2*π, w t x) = ∫ x in (0:ℝ)..2*π, f x) ∧
      ContDiff ℝ ∞ (Function.uncurry X) ∧ ContDiff ℝ ∞ (Function.uncurry Y) ∧
      (∀ a, X 0 a = a) ∧ (∀ t a, deriv (fun s => X s a) t = u t (X t a)) ∧
      (∀ t a, X t (a+2*π) = X t a + 2*π ∧ Y t (X t a) = a ∧ X t (Y t a) = a) ∧
      (∀ t a, deriv (X t) a = exp (∫ s in (0:ℝ)..t, deriv (u s) (X s a)) ∧
        0 < deriv (X t) a ∧ w t (X t a) = f a * deriv (X t) a ∧
        (w t (X t a) = 0 ↔ f a = 0) ∧ (f a = 0 → deriv (w t) (X t a) = deriv f a)) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ (N : ℕ) (z : Fin N → ℝ),
        let Q := fun s => sSup ((fun x => |deriv (u s) x|) '' Icc 0 (2*π))
        let A := fun t => ∑ i, |deriv (u t) (X t (z i))|
        IntervalIntegrable Q volume (-T) T ∧ IntervalIntegrable A volume (-T) T ∧
          (∫ t in -T..T, A t) ≤ N * ∫ t in -T..T, Q t := by
  obtain ⟨w,u,h,_,_⟩ := periodic_de_gregorio f ⟨hf,pf⟩
  obtain ⟨X,m⟩ := global_motion h.velocity h.u_periodic
  have hx := m.smooth h.velocity
  refine ⟨w,u,X,back X,h.vorticity,h.velocity,h.w_periodic,h.u_periodic,h.initial,
    h.normalized,h.strain,h.equation,?_,hx,m.inverse h.velocity h.u_periodic,m.initial,
    fun t a => (m.equation t a).deriv,?_,?_,?_⟩
  · intro t
    have he := h.mean_all t
    rw [Fourier.mean_integral,Fourier.mean_integral] at he
    exact mul_left_cancel₀ (by positivity : (1:ℝ)/(2*π) ≠ 0) he
  · exact fun t a => ⟨m.lift h.velocity h.u_periodic t a,m.left h.velocity t a,
      m.right h.velocity h.u_periodic t a⟩
  · intro t a
    exact ⟨h.jacobian_all m t a,(exp_pos _).trans_eq (h.jacobian_all m t a).symm,
      h.value_all m t a,h.zero_all m t a,h.slope_all m t a⟩
  intro T ht N z Q A
  have hc (i : Fin N) : Continuous (fun t => X t (z i)) := (hx.time _).continuous
  have hu := h.velocity.space_smooth
  have ha : Continuous A := continuous_finsetSum _ (fun i _ =>
    ((ContDiff.continuous hu).comp (continuous_id.prodMk (hc i))).abs)
  refine ⟨(continuous_supNorm hu).intervalIntegrable _ _,ha.intervalIntegrable _ _,?_⟩
  have he := trajectory_sum (neg_le_self ht) h.velocity h.u_periodic
    (fun i t => X t (z i)) hc
  rwa [Fintype.card_fin] at he

end DeGregorio

module
public import DeGregorio.StaticBalance
public import DeGregorio.TimeIntegral
public import DeGregorio.Flow

/-!
# The mean and strain evolution equations

Only a neighborhood of the test time is needed for the Hilbert relation.
The equation for the vorticity is used at the test time alone.
-/

@[expose] public section
open Real Set Filter Topology
open scoped ContDiff
namespace DeGregorio

/-- Regular fields at one time. Global smooth extensions permit ordinary
derivatives at both endpoints of a compact regular time interval. -/
structure EvolvesAt (w u : Field) (t : ℝ) : Prop where
  hw : Smooth w
  hu : Smooth u
  pw : Periodic w
  pu : Periodic u
  strain : ∀ᶠ s in 𝓝 t, Hilbert (w s) (dx u s)
  equation : ∀ x, material u w t x = dx u t x * w t x

theorem Solution.evolvesAt {w₀ : ℝ → ℝ} {w u : Field} (h : Solution w₀ w u) (t : ℝ) :
    EvolvesAt w u t :=
  ⟨h.vorticity, h.velocity, h.w_periodic, h.u_periodic, Eventually.of_forall h.strain, h.equation t⟩

namespace EvolvesAt
variable {w u : Field} {t : ℝ} (h : EvolvesAt w u t)
include h

theorem w_data : SmoothDatum (w t) := ⟨h.hw.space _, h.pw _⟩
theorem u_data : SmoothDatum (u t) := ⟨h.hu.space _, h.pu _⟩
theorem hilbert : Hilbert (w t) (deriv (u t)) := h.strain.self_of_nhds

theorem source : dt w t = Fourier.rhs (u t) (w t) := by
  funext x
  exact eq_sub_of_add_eq (h.equation x)

theorem integral_deriv :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..(2 * π), w s x) 0 t := by
  have hh := h.hw.integral t
  have hz := Fourier.rhs_zero h.u_data h.w_data h.hilbert
  rw [← h.source, Fourier.zero, Complex.ofReal_eq_zero] at hz
  rw [(mul_eq_zero.mp hz).resolve_left (by positivity)] at hh
  exact hh

theorem mean_deriv : HasDerivAt (fun s => Fourier.mean (w s)) 0 t := by
  simp_rw [Fourier.mean_integral]
  simpa only [mul_zero] using h.integral_deriv.const_mul (1 / (2 * π))

theorem strain_law (x : ℝ) :
    material u (dx u) t x =
      (dx u t x ^ 2 - w t x ^ 2 + Fourier.mean (w t) ^ 2) / 2 - Pressure.P (u t) x := by
  have hd := hilbert_time h.hw h.hu.space_smooth t h.strain
  rw [h.source] at hd
  have hg : SmoothDatum (dt (dx u) t) := ⟨h.hu.space_smooth.time_smooth.space t, h.pu.space.time t⟩
  exact Fourier.strain_balance h.u_data h.w_data h.hilbert hg hd x

theorem curvature (x : ℝ) :
    0 ≤ Pressure.P (u t) x ∧ dx u t x ^ 2 / 3 ≤ Pressure.Λ (u t) (w t) x ∧
      deriv (Pressure.P (u t)) x ^ 2 ≤ 2 / 3 * Pressure.P (u t) x * Pressure.Λ (u t) (w t) x :=
  Pressure.pointwise h.u_data h.w_data h.hilbert x

end EvolvesAt

theorem mean_conserved {w u : Field} {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t ∈ Icc 0 T, EvolvesAt w u t) : Fourier.mean (w T) = Fourier.mean (w 0) :=
  Flow.constant hT (fun t ht => (h t ht).mean_deriv)

namespace Pressure

/-- The first identity in (2.1), including the arbitrary mean and the
original odd-weight pressure. The second conclusion is conservation of mass
in differential form for the signed vorticity. -/
theorem strain_evolution (w u : ℝ → ℝ → ℝ) (t x : ℝ)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (pw : ∀ s, Function.Periodic (w s) (2 * π)) (pu : ∀ s, Function.Periodic (u s) (2 * π))
    (hh : ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv (u s) y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w s y : ℂ)) n)
    (he : ∀ y, deriv (fun s => w s y) t + u t y * deriv (w t) y = deriv (u t) y * w t y) :
    let U := fun n : ℕ => AddCircle.fourierCoeffOn two_pi_pos (fun y => (u t y : ℂ)) n
    let a := fun n : ℕ => (U n).re * cos (n * x) - (U n).im * sin (n * x)
    let b := fun n : ℕ => (U n).re * sin (n * x) + (U n).im * cos (n * x)
    let P := ∑' k : ℕ, 2 * (2 * (k : ℝ) + 1) *
      ((∑' n : ℕ, if k < n then a n else 0) ^ 2 + (∑' n : ℕ, if k < n then b n else 0) ^ 2)
    let q := fun s => deriv (u s)
    let m := 1 / (2 * π) * ∫ y in (0 : ℝ)..(2 * π), w t y
    deriv (fun s => q s x) t + u t x * deriv (q t) x =
      (q t x ^ 2 - w t x ^ 2 + m ^ 2) / 2 - P ∧
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..(2 * π), w s y) 0 t := by
  have h : EvolvesAt w u t := ⟨hw,hu,pw,pu,hh,he⟩
  have heq := h.strain_law x
  rw [Fourier.mean_integral] at heq
  exact ⟨heq, h.integral_deriv⟩

end Pressure
end DeGregorio

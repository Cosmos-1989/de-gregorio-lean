module
public import DeGregorio.JetRates

/-!
# The forced Schwarzian oscillator in physical time

The only terms carrying information from the initial profile are the
frequency and the constant forcing. At a zero the formula still holds
without taking a limit.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
open Flow
namespace RegularFlow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem a_rate (α : ℝ) : HasDerivAt (along X (dx (dx u)) α)
    (-deriv (Pressure.P (u T)) (X T α) - w 0 α * dx X T α * dx w T (X T α)) T := by
  have hd := h.final.hu.space_smooth.space_smooth.particle (h.final.ode_at α)
  rw [h.final.strain_gradient, h.advect] at hd
  exact hd

theorem b_rate (α : ℝ) : HasDerivAt (along X (dx w) α)
    (w 0 α * dx X T α * dx (dx u) T (X T α)) T := by
  have hd := h.final.hw.space_smooth.particle (h.final.ode_at α)
  rw [slope_at h.final.hw h.final.hu T h.final.equation, h.advect] at hd
  exact hd

theorem forcing_identity (α : ℝ) :
    material u (dx (dx (dx u))) T (X T α) + dx u T (X T α) * dx (dx (dx u)) T (X T α) =
      dx (dx u) T (X T α) ^ 2 / 2 - dx w T (X T α) ^ 2 - Pressure.Λ (u T) (w T) (X T α) +
        forcing w α - w 0 α ^ 2 * schwarz X T α := by
  rw [h.final.curvature_eq, h.advect, mul_assoc (w 0 α) (dx X T α),
    h.transported_second, h.transported_slope]
  unfold schwarz forcing
  ring

theorem oscillator_rate (α : ℝ) :
    HasDerivAt (fun s => -(dx X s α * dx (dx (dx u)) s (X s α)))
      (-(dx X T α * (dx (dx u) T (X T α) ^ 2 / 2 - dx w T (X T α) ^ 2 -
        Pressure.Λ (u T) (w T) (X T α) + forcing w α - w 0 α ^ 2 * schwarz X T α))) T := by
  have hd := h.final.hu.space_smooth.space_smooth.space_smooth.particle (h.final.ode_at α)
  have hj := h.final.smooth.space_smooth.time_deriv T α
  rw [h.final.jac_rate] at hj
  rw [← h.forcing_identity]
  convert (hj.fun_mul hd).fun_neg using 1
  ring

end RegularFlow
end DeGregorio

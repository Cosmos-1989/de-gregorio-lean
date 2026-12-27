module
public import DeGregorio.ParticleForcing
public import DeGregorio.ReverseClock

/-!
# The particle equations in reverse time

Take all label derivatives before composition with the inverse clock.
The terminal values of the reverse system are evaluated at physical time
zero, so in particular there is no dependence on a terminal norm.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio
open Flow
namespace RegularFlow

variable {w u X : Field} {T α Z : ℝ} {s : ℝ → ℝ} (h : RegularFlow w u X T)
    (c : Clock (jac X α) T Z s) {r : ℝ} (hr : r ∈ Icc 0 Z)
include h c hr

theorem reverse_J : HasDerivAt (jac X α ∘ s) (-along X (dx u) α (s r)) r := by
  have hs := h.shrink (c.maps hr)
  have hj : jac X α (s r) ≠ 0 := (hs.jac_pos α).ne'
  convert (hs.final.jacobian α).self_of_nhds.comp r (c.rate r hr) using 1
  field_simp

theorem reverse_q : HasDerivAt (along X (dx u) α ∘ s)
    (-(along X (dx u) α (s r) ^ 2 - (w 0 α * jac X α (s r)) ^ 2 +
      4 * (|Fourier.mean (w 0)| / 2) ^ 2 - 2 * Pressure.P (u (s r)) (X (s r) α)) /
      (2 * jac X α (s r))) r := by
  have hs := h.shrink (c.maps hr)
  have hd := hs.final.strain_deriv α
  rw [show along X w α (s r) = w 0 α * jac X α (s r) from hs.advect α, hs.mean] at hd
  convert hd.comp r (c.rate r hr) using 1
  rw [div_pow, sq_abs]
  ring

theorem reverse_A : HasDerivAt (fun y => -grad X (s y) α) (along X (dx (dx u)) α (s r)) r := by
  have hs := h.shrink (c.maps hr)
  have hj := (hs.jac_pos α).ne'
  have hd := ((hs.grad_rate α).comp r (c.rate r hr)).fun_neg
  simp only [Function.comp_def, jac] at hd
  unfold along
  convert hd using 1
  field_simp

theorem reverse_a : HasDerivAt (along X (dx (dx u)) α ∘ s)
    (deriv (Pressure.P (u (s r))) (X (s r) α) / jac X α (s r) +
      w 0 α * along X (dx w) α (s r)) r := by
  have hs := h.shrink (c.maps hr)
  have hj := (hs.jac_pos α).ne'
  convert (hs.a_rate α).comp r (c.rate r hr) using 1
  unfold along jac
  field_simp
  ring

theorem reverse_S : HasDerivAt (fun y => schwarz X (s y) α)
    (-(dx X (s r) α * dx (dx (dx u)) (s r) (X (s r) α))) r := by
  have hs := h.shrink (c.maps hr)
  have hj := (hs.jac_pos α).ne'
  have hd := (hs.schwarz_rate α).comp r (c.rate r hr)
  simp only [Function.comp_def, jac] at hd
  convert hd using 1
  field_simp

theorem reverse_D :
    HasDerivAt (fun y => -(dx X (s y) α * dx (dx (dx u)) (s y) (X (s y) α)))
      (along X (dx (dx u)) α (s r) ^ 2 / 2 - along X (dx w) α (s r) ^ 2 -
        Pressure.Λ (u (s r)) (w (s r)) (X (s r) α) + forcing w α -
          w 0 α ^ 2 * schwarz X (s r) α) r := by
  have hs := h.shrink (c.maps hr)
  have hj := (hs.jac_pos α).ne'
  have hd := (hs.oscillator_rate α).comp r (c.rate r hr)
  simp only [Function.comp_def, jac] at hd
  unfold along
  convert hd using 1
  field_simp

end RegularFlow
end DeGregorio

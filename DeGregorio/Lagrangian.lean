module
public import DeGregorio.Evolution
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Evolution in physical time at a fixed label

The square-root transformation is carried out on an open neighborhood
of the test time. The value of the transported vorticity and the conserved
mean use only the previous closed interval.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio

structure FlowAt (w u X : Field) (t : ℝ) : Prop extends EvolvesAt w u t where
  smooth : Smooth X
  initial : ∀ β, X 0 β = β
  ode : ∀ᶠ s in 𝓝 t, ∀ β, dt X s β = u s (X s β)

namespace Flow

def along (X f : Field) (α t : ℝ) := f t (X t α)
def jac (X : Field) (α t : ℝ) := dx X t α
def inverseRoot (J : ℝ → ℝ) (t : ℝ) := (√(J t))⁻¹

theorem root_deriv {J : ℝ → ℝ} {q t : ℝ} (hj : 0 < J t) (dj : HasDerivAt J (q * J t) t) :
    HasDerivAt (inverseRoot J) (-q / 2 * inverseRoot J t) t := by
  have hs := sqrt_pos.mpr hj
  convert (dj.sqrt hj.ne').inv hs.ne' using 1
  · rfl
  unfold inverseRoot
  field_simp
  rw [sq_sqrt hj.le]

theorem root_equation {J q : ℝ → ℝ} {t b m P : ℝ} (hj : 0 < J t)
    (dj : ∀ᶠ s in 𝓝 t, HasDerivAt J (q s * J s) s)
    (dq : HasDerivAt q ((q t ^ 2 - (b * J t) ^ 2 + m ^ 2) / 2 - P) t) :
    let y := inverseRoot J
    HasDerivAt (deriv y) (b ^ 2 / (4 * y t ^ 3) + P * y t / 2 - m ^ 2 * y t / 4) t := by
  have hd := (dj.self_of_nhds).continuousAt
  have he : deriv (inverseRoot J) =ᶠ[𝓝 t] fun s => -q s / 2 * inverseRoot J s := by
    filter_upwards [dj, hd.eventually (lt_mem_nhds hj)] with s hs hpos
    exact (root_deriv hpos hs).deriv
  have hs := sqrt_pos.mpr hj
  have h' := (dq.fun_neg.div_const 2).fun_mul (root_deriv hj dj.self_of_nhds)
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h' using 1
  unfold inverseRoot
  field_simp
  rw [show √(J t) ^ 4 = J t ^ 2 by rw [show 4 = 2 * 2 by decide, pow_mul, sq_sqrt hj.le]]
  ring

end Flow

namespace FlowAt
open Flow
variable {w u X : Field} {t : ℝ} (h : FlowAt w u X t)
include h

theorem ode_at (α : ℝ) : HasDerivAt (fun s => X s α) (u t (X t α)) t := by
  rw [← h.ode.self_of_nhds]
  exact h.smooth.time_deriv _ _

theorem jacobian (α : ℝ) : ∀ᶠ s in 𝓝 t,
    HasDerivAt (jac X α) (along X (dx u) α s * jac X α s) s :=
  h.ode.mono fun s hs => jacobian_deriv h.smooth h.hu s α hs

theorem strain_deriv (α : ℝ) :
    HasDerivAt (along X (dx u) α)
      ((along X (dx u) α t ^ 2 - along X w α t ^ 2 + Fourier.mean (w t) ^ 2) / 2 -
        Pressure.P (u t) (X t α)) t := by
  have hd := h.hu.space_smooth.particle (h.ode_at α)
  rw [h.strain_law] at hd
  exact hd

end FlowAt

namespace Flow

variable {T : ℝ} {w u X : Field} (hT : 0 ≤ T) (h : ∀ t ∈ Icc 0 T, FlowAt w u X t)
include hT h

theorem transport_on (α : ℝ) :
    0 < jac X α T ∧ along X w α T = w 0 α * jac X α T ∧
      (w 0 α = 0 → dx w T (X T α) = dx w 0 α) := by
  have h₀ := h 0 (left_mem_Icc.mpr hT)
  exact (transport hT h₀.hw h₀.hu h₀.smooth h₀.initial
    (fun t ht => (h t ht).ode.self_of_nhds) (fun t ht => (h t ht).equation) α).2

/-- The inverse-cube equation in (2.1). No division by w₀ occurs. -/
theorem inverse_cube (α : ℝ) :
    let y := inverseRoot (jac X α)
    HasDerivAt (deriv y) (w 0 α ^ 2 / (4 * y T ^ 3) +
      Pressure.P (u T) (X T α) * y T / 2 - Fourier.mean (w 0) ^ 2 * y T / 4) T := by
  have ht := h T (right_mem_Icc.mpr hT)
  obtain ⟨hj,hw,_⟩ := transport_on hT h α
  have hd := ht.strain_deriv α
  rw [hw, mean_conserved hT (fun t hh => (h t hh).toEvolvesAt)] at hd
  exact root_equation hj (ht.jacobian α) hd

end Flow
end DeGregorio

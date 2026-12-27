module
public import DeGregorio.StrainJets

/-!
# Differentiating transport at fixed physical time

The identities hold at every label, including isolated and nonisolated
zeros. The only denominator is the positive Jacobian.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio

structure RegularFlow (w u X : Field) (T : ℝ) : Prop where
  time : 0 ≤ T
  holds : ∀ s ∈ Icc 0 T, FlowAt w u X s

namespace Flow
def logJac (X : Field) : Field := fun t α => log (dx X t α)
def grad (X : Field) : Field := fun t α => dx (dx X) t α / dx X t α
def hess (X : Field) : Field := fun t α =>
  dx (dx (dx X)) t α / dx X t α - grad X t α ^ 2
def schwarz (X : Field) : Field := fun t α => hess X t α - grad X t α ^ 2 / 2
def forcing (w : Field) (α : ℝ) : ℝ := dx w 0 α ^ 2 / 2 - w 0 α * dx (dx w) 0 α
end Flow

namespace RegularFlow
open Flow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem shrink {s : ℝ} (hs : s ∈ Icc 0 T) : RegularFlow w u X s :=
  ⟨hs.1, fun t ht => h.holds t (Icc_subset_Icc_right hs.2 ht)⟩

theorem final : FlowAt w u X T := h.holds T (right_mem_Icc.mpr h.time)

theorem first : FlowAt w u X 0 := h.holds 0 (left_mem_Icc.mpr h.time)

theorem jac_pos (α : ℝ) : 0 < dx X T α := (transport_on h.time h.holds α).1

theorem advect (α : ℝ) : w T (X T α) = w 0 α * dx X T α :=
  (transport_on h.time h.holds α).2.1

theorem mean : Fourier.mean (w T) = Fourier.mean (w 0) :=
  mean_conserved h.time (fun s hs => (h.holds s hs).toEvolvesAt)

theorem jac_exp (α : ℝ) : dx X T α = exp (∫ t in (0 : ℝ)..T, dx u t (X t α)) :=
  (transport h.time h.final.hw h.final.hu h.final.smooth h.final.initial
    (fun t ht => (h.holds t ht).ode.self_of_nhds) (fun t ht => (h.holds t ht).equation) α).1

theorem initial_jets : dx X 0 = (fun _ => 1) ∧ dx (dx X) 0 = (fun _ => 0) ∧
    dx (dx (dx X)) 0 = (fun _ => 0) := by
  simp [dx, show X 0 = fun z => z from funext h.final.initial, deriv_id'']

theorem initial_grad (α : ℝ) : grad X 0 α = 0 := by
  simp [grad, h.initial_jets.2.1]

theorem initial_schwarz (α : ℝ) : schwarz X 0 α = 0 := by
  simp [schwarz, hess, h.initial_grad, h.initial_jets.2.2]

theorem log_deriv (α : ℝ) : HasDerivAt (logJac X T) (grad X T α) α :=
  (h.final.smooth.space_smooth.space_deriv T α).log (h.jac_pos α).ne'

theorem grad_deriv (α : ℝ) : HasDerivAt (grad X T) (hess X T α) α := by
  have hj := h.final.smooth.space_smooth
  have hne := (h.jac_pos α).ne'
  convert (hj.space_smooth.space_deriv T α).fun_div (hj.space_deriv T α) hne using 1
  · rfl
  unfold hess grad
  field_simp

theorem log_second (α : ℝ) :
    HasDerivAt (deriv (logJac X T)) (hess X T α) α := by
  rw [show deriv (logJac X T) = grad X T from funext fun x => (h.log_deriv x).deriv]
  exact h.grad_deriv α

theorem transported_slope (α : ℝ) : dx w T (X T α) = dx w 0 α + w 0 α * grad X T α := by
  have hw := h.final.hw
  have hx := h.final.smooth
  have hd := ((hw.space_deriv T (X T α)).comp α (hx.space_deriv T α)).deriv
  have hb := ((hw.space_deriv 0 α).fun_mul (hx.space_smooth.space_deriv T α)).deriv
  rw [show w T ∘ X T = fun z => w 0 z * dx X T z from funext h.advect, hb] at hd
  have hj := (h.jac_pos α).ne'
  unfold grad
  field_simp
  linarith only [hd]

theorem transported_second (α : ℝ) :
    dx X T α * dx (dx w) T (X T α) =
      dx (dx w) 0 α + dx w 0 α * grad X T α + w 0 α * hess X T α := by
  have hw := h.final.hw
  have hd := ((hw.space_smooth.space_deriv T (X T α)).comp α
    (h.final.smooth.space_deriv T α)).deriv
  have hb := ((hw.space_smooth.space_deriv 0 α).fun_add
    ((hw.space_deriv 0 α).fun_mul (h.grad_deriv α))).deriv
  rw [show dx w T ∘ X T = fun z => dx w 0 z + w 0 z * grad X T z
    from funext h.transported_slope, hb] at hd
  linarith only [hd]

end RegularFlow
end DeGregorio

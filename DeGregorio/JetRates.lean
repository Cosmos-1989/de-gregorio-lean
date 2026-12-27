module
public import DeGregorio.LabelJets

/-!
# Evolution of the first three label derivatives

At fixed physical time differentiate the Jacobian equation twice in
the label. Differentiating the quotient giving the Schwarzian then
eliminates all terms involving the second derivative of the flow.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
open Flow

namespace FlowAt
variable {w u X : Field} {t : ℝ} (h : FlowAt w u X t)
include h

theorem jac_rate (α : ℝ) : dt (dx X) t α = dx u t (X t α) * dx X t α :=
  (h.jacobian α).self_of_nhds.deriv

theorem second_rate (α : ℝ) : dt (dx (dx X)) t α =
    dx (dx u) t (X t α) * dx X t α ^ 2 + dx u t (X t α) * dx (dx X) t α := by
  have hd := (((h.hu.space_smooth.space_deriv t _).comp α (h.smooth.space_deriv t α)).fun_mul
    (h.smooth.space_smooth.space_deriv t α)).deriv
  rw [h.smooth.space_smooth.mixed]
  change deriv (dt (dx X) t) α = _
  rw [show dt (dx X) t = fun z => (dx u t ∘ X t) z * dx X t z from funext h.jac_rate, hd]
  simp only [Function.comp_apply]
  ring

theorem third_rate (α : ℝ) : dt (dx (dx (dx X))) t α =
    dx (dx (dx u)) t (X t α) * dx X t α ^ 3 +
    3 * dx (dx u) t (X t α) * dx X t α * dx (dx X) t α +
    dx u t (X t α) * dx (dx (dx X)) t α := by
  have dq := (h.hu.space_smooth.space_deriv t _).comp α (h.smooth.space_deriv t α)
  have da := (h.hu.space_smooth.space_smooth.space_deriv t _).comp α (h.smooth.space_deriv t α)
  have dj := h.smooth.space_smooth.space_deriv t α
  have hd := ((da.fun_mul (dj.fun_pow 2)).fun_add
    (dq.fun_mul (h.smooth.space_smooth.space_smooth.space_deriv t α))).deriv
  rw [h.smooth.space_smooth.space_smooth.mixed]
  change deriv (dt (dx (dx X)) t) α = _
  rw [show dt (dx (dx X)) t = fun z => (dx (dx u) t ∘ X t) z * dx X t z ^ 2 +
    (dx u t ∘ X t) z * dx (dx X) t z from funext h.second_rate, hd]
  simp only [Function.comp_apply]
  ring

end FlowAt

namespace RegularFlow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem grad_rate (α : ℝ) : HasDerivAt (fun s => grad X s α)
    (dx X T α * dx (dx u) T (X T α)) T := by
  have hj := (h.jac_pos α).ne'
  have cx := h.final.smooth.space_smooth
  have hd := (cx.space_smooth.time_deriv T α).fun_div (cx.time_deriv T α) hj
  rw [h.final.second_rate, h.final.jac_rate] at hd
  convert hd using 1
  · rfl
  field_simp
  ring

theorem schwarz_rate (α : ℝ) : HasDerivAt (fun s => schwarz X s α)
    (dx X T α ^ 2 * dx (dx (dx u)) T (X T α)) T := by
  have hj := (h.jac_pos α).ne'
  have cx := h.final.smooth.space_smooth
  have hd := (cx.space_smooth.space_smooth.time_deriv T α).fun_div (cx.time_deriv T α) hj
  rw [h.final.third_rate, h.final.jac_rate] at hd
  have gd := (h.grad_rate α).fun_pow 2
  convert ((hd.fun_sub gd).fun_sub (gd.div_const 2)) using 1
  · rfl
  norm_num [grad]
  field_simp
  ring

end RegularFlow
end DeGregorio

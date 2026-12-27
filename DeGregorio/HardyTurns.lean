module
public import DeGregorio.HardyFinite
public import DeGregorio.MomentValue

/-! # Joining the two halves of one period -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher Moment

variable {f : ℝ → ℝ} {z B ε : ℝ}

theorem profile (hf : SmoothDatum f) (hp : Flux.Profile f B) (h : direction ε)
    (z : ℝ) : Flux.Profile (oriented ε f z) B := by
  have hd := oriented_data h hf z
  refine ⟨(contDiff_infty_iff_deriv.mp hd.1).1,hd.2,hp.pos,?_⟩
  intro x y
  rw [oriented_deriv h hf,oriented_deriv h hf]
  refine (hp.lip _ _).trans_eq ?_
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,show |ε| = 1 from by
    rcases h with rfl|rfl <;> simp,one_mul]

theorem mass_eq (hf : SmoothDatum f) (h : direction ε) (z : ℝ) :
    mass (oriented ε f z) = mass f := by
  have he : Function.Periodic (fun t => |f t|) (2*π) := fun t => congrArg abs (hf.2 t)
  rw [mass,mass]
  congr 1
  rcases h with rfl|rfl
  · simp only [oriented,one_mul]
    rw [intervalIntegral.integral_comp_add_left (fun t => |f t|),add_zero]
    simpa only [zero_add] using he.intervalIntegral_add_eq z 0
  · simp only [oriented,neg_one_mul,abs_neg,← sub_eq_add_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun t => |f t|),sub_zero]
    simpa only [zero_add,sub_add_cancel] using he.intervalIntegral_add_eq (z-2*π) 0

theorem cap_eq (hf : SmoothDatum f) (h : direction ε) (z B : ℝ) :
    capped (oriented ε f z) B = fun t => capped f B (z+ε*t) := by
  funext t
  simp only [capped,Fisher.density,oriented_deriv h hf]
  rw [oriented,abs_mul,show |ε| = 1 from by rcases h with rfl|rfl <;> simp,one_mul]

theorem full_cap (hf : SmoothDatum f) (hp : Flux.Profile f B) {c : ℝ} (hc : f c = 0) (z : ℝ) :
    (∫ t in (0:ℝ)..π, capped (oriented 1 f z) B t) +
    (∫ t in (0:ℝ)..π, capped (oriented (-1) f z) B t) ≤ budget f B c := by
  rw [cap_eq hf right,cap_eq hf left]
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg]
  have hl := capped_int hf.1.continuous hp.pos.le (sub_le_self z pi_pos.le)
  have hr := capped_int hf.1.continuous hp.pos.le (le_add_of_nonneg_right (a:=z) pi_pos.le)
  rw [intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_sub_left,
    add_zero,sub_zero,add_comm,intervalIntegral.integral_add_adjacent_intervals hl hr,
    show z+π=z-π+2*π by ring,(capped_periodic hf.2 B).intervalIntegral_add_eq (z-π) c]
  exact capped_budget hf hp hc

end DeGregorio.Hardy

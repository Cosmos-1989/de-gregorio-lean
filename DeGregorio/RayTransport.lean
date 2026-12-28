module
public import DeGregorio.ArmCutoff

/-! # The physical cutoff is a material cutoff times the limiting Jacobian -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher


def packet (v φ J : ℝ → ℝ) (r : ℝ) := v r * (J r/φ r)^2

def change (v φ J : ℝ → ℝ) (r : ℝ) := packet v φ J r - raw v r

structure Reparam (v f φ J : ℝ → ℝ) : Prop where
  left : ∃ C, Tip v C
  right : ∃ C, Tip f C
  zero : φ 0 = 0
  top : φ (2*π) = 2*π
  diff : ∀ r, HasDerivAt φ (J r) r
  jac : Continuous J
  pos : ∀ r, 0 < J r
  carry : ∀ r, f (φ r) = v r*J r

namespace Reparam
variable {v f φ J : ℝ → ℝ} {r a : ℝ} (h : Reparam v f φ J)
include h

theorem cont : Continuous φ :=
  continuous_iff_continuousAt.mpr fun r => (h.diff r).continuousAt

theorem inc : StrictMono φ :=
  strictMono_of_deriv_pos fun r => (h.diff r).deriv.symm ▸ h.pos r

theorem width (hr : 0 < r) : 0 < φ r := h.zero.ge.trans_lt (h.inc hr)

theorem small : Tendsto φ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa only [h.zero] using (h.cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0)),
    eventually_mem_nhdsWithin.mono fun _ hr => h.width hr⟩

theorem ratio : Tendsto (fun r => φ r / r) (𝓝[>] (0:ℝ)) (𝓝 (J 0)) := by
  apply (h.diff 0).tendsto_slope_zero_right.congr
  intro x
  rw [smul_eq_mul,zero_add,h.zero,sub_zero,div_eq_mul_inv,mul_comm]

theorem slope_eq : slope f = slope v := by
  obtain ⟨_,hl⟩ := h.left
  obtain ⟨_,hr⟩ := h.right
  have hi := (hl.limit.mul (h.jac.tendsto 0 |>.mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0)))).div h.ratio (h.pos 0).ne'
  rw [mul_div_cancel_right₀ _ (h.pos 0).ne'] at hi
  refine tendsto_nhds_unique (hr.limit.comp h.small) (hi.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ha : 0 < r := hr
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [h.carry]
  have hb := h.width ha
  field_simp

theorem substitute (g : ℝ → ℝ) (a : ℝ) :
    (∫ r in a..2*π, g (φ r)*J r) = ∫ r in φ a..2*π, g r := by
  refine (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g:=g) (a:=a) (b:=2*π) h.cont.continuousOn
    (fun r _ => h.diff r) (fun r _ => (h.pos r).le)).trans ?_
  rw [h.top]

theorem packet_eq (r : ℝ) : packet v φ J r = raw f (φ r)*J r := by
  rw [packet,raw,h.carry,div_pow]
  ring

theorem spatial : ContinuousOn (change v φ J) (Ioi 0) := by
  obtain ⟨_,hl⟩ := h.left
  have hi := continuous_id.continuousOn (s:=Ioi (0:ℝ))
  exact (hl.cont.continuousOn.mul ((h.jac.continuousOn.div h.cont.continuousOn
    (fun _ hr => (h.width hr).ne')).pow 2)).sub
    (hl.cont.continuousOn.div (hi.pow 2) (fun _ hr => pow_ne_zero _ (ne_of_gt hr)))

end Reparam
end DeGregorio.Local

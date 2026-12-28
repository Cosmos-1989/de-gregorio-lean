module
public import DeGregorio.OmittedWork

/-! # Exact splitting into the action of the principal arcs and the discarded action -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Material Moment Line


variable {ι : Type*}

def Division.sourceAction (d : Division ι) (g f : ℝ → ℝ) (ε : ℝ) (i : ι) :=
  action (d.ray g ε i) (transform (oriented ε f (d.mid i)))

theorem action_sub {P Q : ℝ → ℝ} (hp : Continuous P) (hq : Continuous Q) (v : ℝ → ℝ) :
    action v (fun r => P r-Q r) = fun r => action v P r-action v Q r := by
  funext r
  simp only [action,endpoint,intervalIntegral.integral_sub
    (hp.intervalIntegrable (μ:=volume) 0 r) (hq.intervalIntegrable 0 r)]
  ring

theorem action_velocity {f u : ℝ → ℝ} {ε : ℝ} (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (he : direction ε) (z : ℝ) (v : ℝ → ℝ) (r : ℝ) :
    action v (transform (oriented ε f z)) r = π * work v (relative ε u z) r := by
  rw [action,strain_velocity he hf hu hh,endpoint,
    velocity_average (relative_data he hu z) (relative_zero _ _),work]
  ring

namespace Slice

variable {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem source_sub (he : direction ε) (i : ι) :
    d.sourceAction g g ε i = fun r =>
      d.sourceAction g f ε i r - d.sourceAction g (rest f E) ε i r := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth h.smooth
  obtain ⟨hc,hr⟩ := masked_test h.assigned.pattern ht
  have h₁ := turned_test he ht (d.mid i)
  have h₂ := turned_test he hr (d.mid i)
  have heq : (fun r => oriented ε f (d.mid i) r - oriented ε (rest f E) (d.mid i) r) =
      oriented ε g (d.mid i) := by
    funext r
    rw [oriented,oriented,oriented,rest,← mul_sub,sub_sub_cancel]
  have hd := turned_test he hc (d.mid i)
  rw [← heq] at hd
  have hv := funext (difference h₁ h₂ hd)
  rw [heq] at hv
  unfold Division.sourceAction
  rw [hv,action_sub h₁.transform_cont h₂.transform_cont]

theorem full_action (he : direction ε) (i : ι) :
    IntegrableOn (d.sourceAction g f ε i) (Ioi 0) ∧
    2 * (∫ r in Ioi (0:ℝ), d.sourceAction g f ε i r) = d.workAt g u ε i := by
  have ht := h.masked he i
  have hi := work_int ht.smooth (relative_data he h.velo (d.mid i)) ht.zero (relative_zero _ _)
  obtain ⟨_,ht'⟩ := Flux.test_of_smooth h.smooth
  have hm := (turned_test he ht' (d.mid i)).transform_cont
  have ha : IntegrableOn (d.sourceAction g f ε i) (Ioi 0) := by
    refine ((hi.integrable.const_mul π).abs).mono'
      (action_meas ht.cont hm).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    rw [norm_eq_abs,Division.sourceAction,← action_velocity h.smooth h.velo h.strain he,
      action,action,abs_mul,abs_mul,abs_of_nonneg (ht.positive _)]
    exact mul_le_mul_of_nonneg_right (ht.upper r) (abs_nonneg _)
  refine ⟨ha,?_⟩
  have hz : ∀ᵐ r ∂volume.restrict (Ioi (2*π)), d.sourceAction g f ε i r = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Division.sourceAction,action,d.ray_right (mem_Ioi.mp hr).le,zero_mul]
  rw [← Ioc_union_Ioi_eq_Ioi two_pi_pos.le] at ha ⊢
  obtain ⟨hl,hr⟩ := integrableOn_union.mp ha
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl hr,
    integral_eq_zero_of_ae hz,add_zero,← intervalIntegral.integral_of_le two_pi_pos.le,
    Division.workAt,bulkWork]
  simp only [Division.sourceAction,action_velocity h.smooth h.velo h.strain he,
    intervalIntegral.integral_const_mul,mul_assoc]

end Slice
end DeGregorio.Local

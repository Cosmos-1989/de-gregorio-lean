module
public import DeGregorio.PairGain
public import DeGregorio.PairCubic
public import DeGregorio.TipLower

/-! # Energy comparison after changing the profile on one interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


theorem cube_eval {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi a, (r^3)⁻¹) = 1/(2*a^2) := by
  have he := integral_Ioi_rpow_of_lt (a:=-(3:ℝ)) (by norm_num) ha
  refine (setIntegral_congr_fun measurableSet_Ioi (g:=fun t : ℝ => t^(-(3:ℝ))) ?_).trans
    (he.trans ?_)
  · intro t ht
    dsimp only
    rw [Real.rpow_neg (ha.trans ht).le,Real.rpow_ofNat]
  rw [show -(3:ℝ)+1= -(2:ℝ) by norm_num,rpow_neg ha.le,Real.rpow_ofNat]
  field_simp

namespace Update
variable {f g : ℝ → ℝ} {c d M H a : ℝ} (h : Update f g c d M H)
include h

theorem cost_at (ha : 0 < a) (he : d/2 ≤ a) :
    ordered g a ≤ ordered f a + 17160*M*H := by
  obtain ⟨_,hf⟩ := profile_of_smooth h.old
  obtain ⟨_,hg⟩ := profile_of_smooth h.new
  have hi := hf.ordered_tail ha
  have hj := (Fisher.inverse_cube_tail ha).integrable.const_mul (8580*M*H*d^2)
  have ht := setIntegral_mono_on (hg.ordered_tail ha) (hi.integrable.add hj)
    measurableSet_Ioi (by
      intro r hr
      have hr' := ha.trans (mem_Ioi.mp hr)
      refine (div_le_div_of_nonneg_right (h.long (he.trans (le_of_lt hr))) (by positivity :
        0 ≤ r^4)).trans_eq ?_
      simp only [Pi.add_apply]
      field_simp)
  simp only [Pi.add_apply] at ht
  rw [integral_add hi.integrable hj,integral_const_mul,cube_eval ha] at ht
  rw [hf.ordered_eq ha,hg.ordered_eq ha]
  have hm := h.size
  have hh := h.cost
  refine ht.trans (add_le_add le_rfl ?_)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hd := h.pos
  have hh' : d^2 ≤ (2*a)^2 := pow_le_pow_left₀ hd.le (by linarith) _
  linarith only [mul_le_mul_of_nonneg_left hh' (show 0 ≤ M*H by positivity)]

theorem truncated (ha : 0 < a) :
    ordered g a ≤ ordered f a + 17160*M*H := by
  rcases le_total (d/2) a with he|he
  · exact h.cost_at ha he
  obtain ⟨_,hf⟩ := profile_of_smooth h.old
  obtain ⟨_,hg⟩ := profile_of_smooth h.new
  obtain ⟨hi,hi'⟩ := hf.ordered_split ha he
  obtain ⟨hj,hj'⟩ := hg.ordered_split ha he
  rw [hi',hj',add_assoc]
  exact add_le_add (intervalIntegral.integral_mono_on he hj hi
    (fun r hr => div_le_div_of_nonneg_right (h.close (ha.trans_le hr.1) hr.2) (by positivity)))
    (h.cost_at (ha.trans_le he) le_rfl)

theorem energy_jump (he : logCoeff g = logCoeff f) :
    energy g ≤ energy f + 17160*M*H := by
  obtain ⟨_,hf⟩ := profile_of_smooth h.old
  obtain ⟨_,hg⟩ := profile_of_smooth h.new
  refine le_of_tendsto_of_tendsto hg.energy_limit (hf.energy_limit.add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [he]
  linarith only [h.truncated (mem_Ioi.mp hr)]

end Update
end DeGregorio.Material

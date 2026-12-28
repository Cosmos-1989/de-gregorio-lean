module
public import DeGregorio.LateInterval
public import DeGregorio.SobolevStatement

/-! # Vorticity must concentrate at a nonflat zero at any finite obstruction -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flat Sobolev Galerkin

namespace Critical
variable {w u X : Field} {T : ℝ} (h : Critical w u X T)
include h

theorem unbounded (B : ℝ) : ∃ t ∈ Ico 0 T, B < square (w t) := by
  let C := max B 0
  let δ := min T (radius C)
  have hC : 0 ≤ C := le_max_right _ _
  have hd : 0 < δ := lt_min h.pos (radius_pos hC)
  have h₁ : δ ≤ T := min_le_left _ _
  have h₂ : δ ≤ radius C := min_le_right _ _
  let t := T-δ/2
  have ht : t ∈ Ico 0 T := ⟨by unfold t; linarith,by unfold t; linarith⟩
  refine ⟨t,ht,?_⟩
  by_contra! he
  have hx : square (w t) ≤ C := he.trans (le_max_left _ _)
  have hr : radius C ≤ radius (square (w t)) := by
    rw [radius_eq,radius_eq]
    have hp := square_nonneg (w t)
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have hl := h.lower t ht
  unfold t at hl hr
  linarith only [hl,hr,h₂,hd]

theorem integral_unbounded (M : ℝ) :
    ∃ t ∈ Ico 0 T, M < ∫ s in (0:ℝ)..t, supNorm (w s) := by
  let C := log (1+height (w 0)) + 2232*(T + M)
  obtain ⟨t,ht,he⟩ := h.unbounded (exp (exp C))
  obtain ⟨p⟩ := h.segment t ht
  have hi := integrated ht.1 p.regular.final.hw p.regular.final.hu
    p.regular.final.pw p.regular.final.pu
    (fun s hs => (p.regular.holds s hs).equation)
    (fun s hs => (p.regular.holds s hs).toEvolvesAt.hilbert)
  have e : (∫ s in (0:ℝ)..t, supNorm (p.W s)) =
      ∫ s in (0:ℝ)..t, supNorm (w s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun s hs => congrArg supNorm (p.hw s hs)
  rw [p.w₀,p.w_end,e] at hi
  refine ⟨t,ht,?_⟩
  by_contra! hd
  have hl : log (1+height (w t)) ≤ C := by unfold C; linarith only [hi,ht.2,hd]
  have h₁ := exp_le_exp.mpr hl
  rw [exp_log (add_pos_of_pos_of_nonneg one_pos (height_ge _))] at h₁
  have h₂ := exp_le_exp.mpr (show height (w t) ≤ exp C by linarith only [h₁])
  rw [Sobolev.height,exp_log (add_pos_of_pos_of_nonneg one_pos (square_nonneg _))] at h₂
  linarith only [h₂,he]

theorem grows (M : ℝ) : ∃ t ∈ Ico 0 T, ∃ x, M < |w t x| := by
  by_contra! hc
  obtain ⟨t,ht,hb⟩ := h.integral_unbounded (T*M)
  have hM := (abs_nonneg _).trans (hc 0 ⟨le_rfl,h.pos⟩ 0)
  obtain ⟨p⟩ := h.segment t ht
  have hd : ContinuousOn (fun s => supNorm (w s)) (Icc 0 t) :=
    (continuous_supNorm p.regular.final.hw).continuousOn.congr
      (fun s hs => congrArg supNorm (p.hw s hs).symm)
  have he : (∫ s in (0:ℝ)..t, supNorm (w s)) ≤ ∫ _ in (0:ℝ)..t, M := by
    apply intervalIntegral.integral_mono_on ht.1
    · exact (hd.intervalIntegrable_of_Icc ht.1)
    · exact intervalIntegrable_const
    intro s hs
    apply csSup_le ⟨_,mem_image_of_mem _ (left_mem_Icc.mpr two_pi_pos.le)⟩
    rintro _ ⟨x,_,rfl⟩
    exact hc s ⟨hs.1,hs.2.trans_lt ht.2⟩ x
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at he
  exact hb.not_ge (he.trans (mul_le_mul_of_nonneg_right ht.2.le hM))

theorem has_exceptional : (exceptional w X T).Nonempty := by
  by_contra he
  have hb (x : ℝ) (_ : x ∈ Icc 0 (2*π)) : locallyBounded (Flow.trace X w) T x := by
    by_contra hn
    exact he ⟨x,hn⟩
  obtain ⟨M,hm⟩ := compact_uniform isCompact_Icc hb
  obtain ⟨t,ht,y,hy⟩ := h.grows M
  obtain ⟨p⟩ := h.segment t ht
  obtain ⟨x,hx⟩ := p.regular.onto y
  rw [p.x_end] at hx
  obtain ⟨z,hz,e⟩ := (h.periodic ht).exists_mem_Ico two_pi_pos x 0
  rw [zero_add] at hz
  rw [← hx] at hy
  exact hy.not_ge ((congrArg abs e).le.trans (hm z (Ico_subset_Icc_self hz) t ht))

end Critical
end DeGregorio

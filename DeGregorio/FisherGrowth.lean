module
public import DeGregorio.FisherGradient

/-!
# Linear growth from every zero

Apply the integrated Young inequality on the whole interval with
parameter equal to its reciprocal length. The supremum of the profile
is bounded by its variation and one copy of the variation cancels.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

theorem absorb {d V Y S : ℝ} (hd : 0 < d)
    (h : 2*(1/d)*V ≤ (1/d)^2 * (d*V) + Y + d*(4*(1/d)*S)) :
    V ≤ d*(Y+4*S) := by
  field_simp at h
  linarith only [h]

namespace Control
variable {f : ℝ → ℝ} {B c S l r z x : ℝ} (h : Control f B c S)
include h

theorem from_root (hz : z ∈ Icc l r) (he : f z = 0) (hx : x ∈ Icc l r) :
    |f x| ≤ variation f l r := by simpa only [he,sub_zero] using h.osc hz hx

theorem root_variation (hz : z ∈ Icc l r) (he : f z = 0) (hd : r-l ≤ 2*π) :
    variation f l r ≤ (r-l)*(budget f B c+4*S) := by
  rcases (hz.1.trans hz.2).eq_or_lt with hl|hl
  · subst r; simp [variation]
  have hi := h.profile.diff.continuous.abs.intervalIntegrable (μ := volume) l r
  have hu := intervalIntegral.integral_mono_on hl.le hi
    (intervalIntegrable_const (c := variation f l r)) (fun _ hx => h.from_root hz he hx)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hu
  have hp := sub_pos.mpr hl
  apply absorb hp
  exact (h.variation_le hl.le hd (t := 1/(r-l)) (by positivity)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) le_rfl) le_rfl)

theorem growth (he : f z = 0) (hd : |x-z| ≤ 2*π) :
    |f x| ≤ |x-z| *(budget f B c+4*S) := by
  rcases le_total z x with hl|hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hd ⊢
    have hz : z ∈ Icc z x := ⟨le_rfl,hl⟩
    exact (h.from_root hz he ⟨hl,le_rfl⟩).trans (h.root_variation hz he hd)
  rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub] at hd ⊢
  have hz : z ∈ Icc x z := ⟨hl,le_rfl⟩
  exact (h.from_root hz he ⟨le_rfl,hl⟩).trans (h.root_variation hz he hd)

theorem local_energy (hz : z ∈ Icc l r) (he : f z = 0) (hd : r-l ≤ 2*π) :
    energy f l r ≤ (r-l)*(budget f B c+4*S)^2 := by
  have hw : ∀ x ∈ Icc l r, |f x| ≤ (r-l)*(budget f B c+4*S) :=
    fun _ hx => (h.from_root hz he hx).trans (h.root_variation hz he hd)
  refine (h.energy_le (hz.1.trans hz.2) hd hw).trans ?_
  rw [mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hz.1.trans hz.2))
  nlinarith only [sq_nonneg S,mul_nonneg h.nonneg h.S_nonneg]

theorem sup_le_variation : supNorm f ≤ variation f 0 (2*π) := by
  have hp : Function.Periodic (fun x => |deriv f x|) (2*π) :=
    fun t => congrArg abs (periodic_deriv h.smooth.2 t)
  have hv : variation f c (c+2*π) = variation f 0 (2*π) := by
    simpa only [variation,zero_add] using hp.intervalIntegral_add_eq c 0
  rw [← hv]
  refine csSup_le ⟨|f 0|,0,⟨le_rfl,two_pi_pos.le⟩,rfl⟩ ?_
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨y,hy,hxy⟩ := h.smooth.2.exists_mem_Ico two_pi_pos x c
  dsimp only
  rw [hxy]
  exact h.from_root ⟨le_rfl,le_add_of_nonneg_right two_pi_pos.le⟩ h.root (Ico_subset_Icc_self hy)

end Control
end DeGregorio.Fisher

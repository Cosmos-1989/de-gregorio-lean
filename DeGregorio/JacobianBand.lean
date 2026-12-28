module
public import DeGregorio.PastStrain

/-! # Control of particle separations by the Jacobian on a label interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.RegularFlow
open Flow

variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

/-- A two-sided secant formula, including coincident labels. -/
theorem label_secant (z y : ℝ) :
    ∃ b ∈ uIcc z y, X T y - X T z = dx X T b * (y-z) := by
  have hc := (h.final.smooth.space T).continuous.continuousOn
    (s := Icc (min z y) (max z y))
  rcases lt_trichotomy z y with hy|hy|hy
  · rw [min_eq_left hy.le,max_eq_right hy.le] at hc
    obtain ⟨b,hb,he⟩ := exists_hasDerivAt_eq_slope _ _ hy hc
      (fun b _ => h.final.smooth.space_deriv T b)
    exact ⟨b,mem_uIcc.mpr (.inl ⟨hb.1.le,hb.2.le⟩),
      ((eq_div_iff (sub_ne_zero.mpr hy.ne')).mp he).symm⟩
  · exact ⟨z,left_mem_uIcc,by rw [hy]; ring⟩
  rw [min_eq_right hy.le,max_eq_left hy.le] at hc
  obtain ⟨b,hb,he⟩ := exists_hasDerivAt_eq_slope _ _ hy hc
    (fun b _ => h.final.smooth.space_deriv T b)
  exact ⟨b,mem_uIcc.mpr (.inr ⟨hb.1.le,hb.2.le⟩),by
    linear_combination (eq_div_iff (sub_ne_zero.mpr hy.ne')).mp he⟩

theorem label_dist (z y : ℝ) :
    ∃ b ∈ uIcc z y, |X T y - X T z| = dx X T b * |y-z| := by
  obtain ⟨b,hb,he⟩ := h.label_secant z y
  exact ⟨b,hb,by rw [he,abs_mul,abs_of_pos (h.jac_pos b)]⟩

theorem log_separation (z y : ℝ) :
    |logJac X T y - logJac X T z| ≤
      ∫ t in (0:ℝ)..T, |dx u t (X t y)-dx u t (X t z)| := by
  have hc := h.final.hu.space_smooth.along h.final.smooth
  change ∀ a, Continuous (fun t => dx u t (X t a)) at hc
  unfold logJac
  rw [h.jac_exp y,h.jac_exp z,log_exp,log_exp,
    ← intervalIntegral.integral_sub ((hc y).intervalIntegrable _ _)
      ((hc z).intervalIntegrable _ _)]
  exact intervalIntegral.abs_integral_le_integral_abs h.time

theorem log_until (z y : ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |logJac X s y - logJac X s z| ≤
      ∫ t in (0:ℝ)..T, |dx u t (X t y)-dx u t (X t z)| := by
  have hc := h.final.hu.space_smooth.along h.final.smooth
  exact ((h.shrink hs).log_separation z y).trans
    (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (Eventually.of_forall fun _ => abs_nonneg _) (((hc y).sub (hc z)).abs.intervalIntegrable _ _))

theorem jac_close {z y k : ℝ} (hk : 0 ≤ k) (hs : k ≤ 1/4)
    (hl : |logJac X T y - logJac X T z| ≤ k) :
    |dx X T y - dx X T z| ≤ 2*k*dx X T z := by
  have hp := h.jac_pos z
  have hn := h.jac_pos y
  unfold logJac at hl
  rw [← log_div hn.ne' hp.ne'] at hl
  have h₁ := exp_le_exp.mpr (abs_le.mp hl).1
  have h₂ := exp_le_exp.mpr (abs_le.mp hl).2
  rw [exp_log (div_pos hn hp)] at h₁ h₂
  have he := exp_bound_div_one_sub_of_interval hk (by linarith)
  have hu : exp k ≤ 1+2*k := he.trans (by
    rw [div_le_iff₀ (by linarith)]
    nlinarith)
  have ha := (div_le_iff₀ hp).mp (h₂.trans hu)
  have hb := (le_div_iff₀ hp).mp ((one_sub_le_exp_neg k).trans h₁)
  rw [abs_le]
  constructor <;> nlinarith

end DeGregorio.RegularFlow

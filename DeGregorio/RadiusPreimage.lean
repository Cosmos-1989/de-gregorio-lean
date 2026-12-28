module
public import DeGregorio.DyadicRadius

/-! # Transferring a physical interval to label space at a fixed terminal time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


variable {w u X : Field} {T z b h t : ℝ} (f : RegularFlow w u X T)
include f

theorem ratio_from_strain
    (hg : (∫ s in (0:ℝ)..T, |dx u s (X s b)-dx u s (X s z)|) ≤ log (5/4))
    (ht : t ∈ Icc 0 T) :
    4/5 * dx X t z ≤ dx X t b ∧ dx X t b ≤ 5/4 * dx X t z := by
  have hp := (f.shrink ht).jac_pos z
  have hq := (f.shrink ht).jac_pos b
  have hx := (f.log_until z b ht).trans hg
  unfold logJac at hx
  rw [← log_div hq.ne' hp.ne'] at hx
  have hl := exp_le_exp.mpr (abs_le.mp hx).1
  have hu := exp_le_exp.mpr (abs_le.mp hx).2
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 5/4),exp_log (div_pos hq hp)] at hl
  rw [exp_log (by norm_num : (0:ℝ) < 5/4),exp_log (div_pos hq hp)] at hu
  norm_num at hl
  exact ⟨(le_div_iff₀ hp).mp hl,(div_le_iff₀ hp).mp hu⟩

theorem preimage_half (hh : 0 < h)
    (hg : ∀ y, |X T y-X T z| ≤ h →
      (∫ s in (0:ℝ)..T, |dx u s (X s y)-dx u s (X s z)|) ≤ log (5/4))
    (hb : |b-z| ≤ h/(2*dx X T z)) : |X T b-X T z| ≤ h := by
  by_contra! he
  have hz := f.jac_pos z
  let F := fun y => |X T y-X T z|
  have hc : Continuous F := ((f.final.smooth.space T).continuous.sub continuous_const).abs
  have hm : h ∈ uIcc (F z) (F b) :=
    mem_uIcc.mpr (.inl ⟨by simpa only [F,sub_self,abs_zero] using hh.le,he.le⟩)
  obtain ⟨y,hy,hv⟩ := intermediate_value_uIcc hc.continuousOn hm
  change |X T y-X T z| = h at hv
  obtain ⟨a,ha,hd⟩ := f.label_dist z y
  have hu := (RegularFlow.inner_label (f.increasing.monotone.mapsTo_uIcc ha)).trans hv.le
  have hr := (ratio_from_strain f (hg a hu) (right_mem_Icc.mpr f.time)).2
  have hx := (le_div_iff₀ (by positivity : 0 < 2*dx X T z)).mp
    ((RegularFlow.inner_label hy).trans hb)
  linarith only [hv,hd,hx,hh,mul_le_mul_of_nonneg_right hr (abs_nonneg (y-z))]

end DeGregorio.Material

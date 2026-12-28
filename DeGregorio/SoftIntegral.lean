module
public import DeGregorio.EdgeSum

/-! # The entire short-range error from pairs with one bounded endpoint -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def soft (W : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  (∫ x in (0:ℝ)..2*π, hit W f r x + hit W f (-r) (x+r))/r^3

def overhead (K W Y : ℝ) := 64*K*Y*W*L Y

variable {f : ℝ → ℝ} {c S W Y r s K₀ K₁ : ℝ}
  (g : LevelBounds f c S K₀ K₁) (hu : level f c K₀ K₁ ≤ Y)

theorem soft_meas (hf : Continuous f) (W : ℝ) : Measurable (soft W f) := by
  have hh : Continuous (fun r => ∫ x in (0:ℝ)..2*π,
      hit W f r x + hit W f (-r) (x+r)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold hit clipped
    fun_prop
  exact hh.measurable.div (measurable_id.pow_const 3)

theorem soft_nonneg (hw : 0 ≤ W) (f : ℝ → ℝ) (hr : 0 ≤ r) : 0 ≤ soft W f r :=
  div_nonneg (intervalIntegral.integral_nonneg two_pi_pos.le
    (fun _ _ => add_nonneg (clipped_nn hw _ _) (clipped_nn hw _ _))) (pow_nonneg hr _)

include g hu

theorem soft_bound (hw : 1 ≤ W) :
    IntegrableOn (soft W f) (Ioc 0 π) ∧ (∫ r in Ioc 0 π, soft W f r) ≤ overhead K₁ W Y := by
  have hy := g.one.trans hu
  have hk := zero_lt_one.trans_le (k_one g)
  have hp := zero_lt_one.trans_le hy
  have ht := zero_lt_one.trans_le hw
  have hl := weight_int hy
  let C := 16*K₁*Y*W
  have hc : 0 ≤ C := by unfold C; positivity
  have hi := hl.1.integrable.const_mul C
  have he : ∀ᵐ r ∂volume.restrict (Ioc 0 π), soft W f r ≤ C*weight Y r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [soft,div_le_iff₀ (pow_pos hr.1 _)]
    exact two_edges g hu hw hr.1
  have hf : IntegrableOn (soft W f) (Ioc 0 π) := by
    refine hi.mono' (soft_meas g.data.smooth.1.continuous W).aestronglyMeasurable ?_
    filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with r hr hh
    rwa [norm_eq_abs,abs_of_nonneg (soft_nonneg ht.le f hh.1.le)]
  refine ⟨hf,(integral_mono_ae hf hi he).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hl.2 hc).trans_eq (by unfold C overhead; ring)

end DeGregorio.Crossing

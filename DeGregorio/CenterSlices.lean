module
public import DeGregorio.QuadrantSlices
public import DeGregorio.MixedExpansion

/-! # The cubic forms on lines of constant separation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Ray Moment


def wedge (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ) (p : ℝ × ℝ) :=
  K (f (z-p.2)) (f (z+p.1))/(p.1+p.2)^3

def same (a b : ℝ) := max (a*b) 0
def opp (a b : ℝ) := -a*b
def up (a b : ℝ) := max (-a) 0 * max b 0

variable {K : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {z r : ℝ}

theorem through_eq (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ) (hr : 0 < r) :
    through K f z r = slice (wedge K f z) r := by
  let h := fun x => K (f x) (f (x+r))
  have he := intervalIntegral.integral_comp_add_left h (z-r) (a:=0) (b:=r)
  rw [add_zero,sub_add_cancel] at he
  change (∫ x in z-r..z, h x)/r^3 = _
  rw [← he,intervalIntegral.integral_of_le hr.le,integral_Ioc_eq_integral_Ioo,
    ← integral_div,slice]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  dsimp only [h,wedge]
  rw [show z-r+t = z-(r-t) by ring,show z-(r-t)+r=z+t by ring,add_sub_cancel]

theorem through_integral (h : Integrable (wedge K f z) quadrant) :
    Integrable (through K f z) ray ∧
      (∫ r, through K f z r ∂ray) = ∫ p, wedge K f z p ∂quadrant := by
  have he : through K f z =ᵐ[ray] slice (wedge K f z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact through_eq K f z hr
  exact ⟨(slices h).1.congr he.symm,(integral_congr_ae he).trans (slices h).2⟩

theorem opp_eq (f : ℝ → ℝ) (z : ℝ) :
    wedge opp f z = Mixed.tensor (oriented 1 f z) (oriented (-1) f z) (Mixed.cubic 0) := by
  ext p
  simp only [wedge,opp,Mixed.tensor,Moment.oriented,one_mul,neg_one_mul,← sub_eq_add_neg,
    Mixed.cubic,add_zero]
  ring

theorem opp_int (hf : SmoothDatum f) (hz : f z = 0) : Integrable (wedge opp f z) quadrant := by
  rw [opp_eq]
  exact (Mixed.cubic_kernel le_rfl).integral (ray_admissible hf hz right)
    (ray_admissible hf hz left)

theorem same_int (hf : SmoothDatum f) (hz : f z = 0) : Integrable (wedge same f z) quadrant := by
  have hh := opp_int hf hz
  refine hh.abs.mono' ?_ ?_
  · have hc := hf.1.continuous
    have hm : Continuous (fun p : ℝ × ℝ => same (f (z-p.2)) (f (z+p.1))) := by
      unfold same; fun_prop
    exact (hm.measurable.div ((measurable_fst.add measurable_snd).pow_const 3)).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  rw [norm_eq_abs,wedge,wedge,abs_div,abs_div,opp,abs_mul,abs_neg,← abs_mul]
  exact div_le_div_of_nonneg_right (by
    rw [same,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

end DeGregorio.Crossing

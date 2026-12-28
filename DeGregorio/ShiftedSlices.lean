module
public import DeGregorio.SliceReduction

/-! # Line integrals of a shifted cubic kernel at fixed physical separation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Crossing Mixed


variable {F : ℝ × ℝ → ℝ} {h r : ℝ}

theorem slice_off (F : ℝ × ℝ → ℝ) (hr : r ≤ 0) : slice F r = 0 := by
  rw [slice,Ioo_eq_empty_of_le hr,setIntegral_empty]

theorem shifted_slices (hh : 0 ≤ h) (hi : Integrable F quadrant) :
    IntegrableOn (fun r => slice F (r-h)) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), slice F (r-h)) = ∫ p, F p ∂quadrant := by
  obtain ⟨hs,he⟩ := slices hi
  have hz (r : ℝ) (hr : r ∉ Ioi (0:ℝ)) : slice F r = 0 :=
    slice_off _ (le_of_not_gt hr)
  have ht : Integrable (slice F) :=
    (integrableOn_iff_integrable_of_support_subset
      (fun r hr => Classical.byContradiction fun hn => hr (hz r hn))).mp hs
  refine ⟨((measurePreserving_sub_right volume h).integrable_comp_emb
    (MeasurableEquiv.subRight h).measurableEmbedding |>.mpr ht).integrableOn,?_⟩
  have hv (r : ℝ) (hr : r ∉ Ioi (0:ℝ)) : slice F (r-h) = 0 :=
    slice_off _ (sub_nonpos.mpr ((le_of_not_gt hr).trans hh))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv,integral_sub_right_eq_self,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact he

variable {n p : ℝ → ℝ}

def stripProduct (n p : ℝ → ℝ) (d x : ℝ) := n x*p (d-x)

theorem slice_dominates (hn : Continuous n) (hp : Continuous p)
    (zn : ∀ x, x ≤ 0 → n x = 0) (zp : ∀ x, x ≤ 0 → p x = 0)
    (nn : ∀ x, 0 ≤ n x) (np : ∀ x, 0 ≤ p x)
    (a b : ℝ) (hab : a ≤ b) (hr : 0 < r) (h z : ℝ) :
    (∫ x in a..b, stripProduct n p (r-h) (z-x))/r^3 ≤
      slice (tensor n p (cubic h)) (r-h) := by
  have hc : Continuous (stripProduct n p (r-h)) :=
    hn.mul (hp.comp (continuous_const.sub continuous_id))
  have hz (x : ℝ) (hx : x ∉ Ioo (0:ℝ) (r-h)) : stripProduct n p (r-h) x = 0 := by
    unfold stripProduct
    by_cases ha : 0 < x
    · rw [zp _ (sub_nonpos.mpr (le_of_not_gt fun h => hx ⟨ha,h⟩)),mul_zero]
    rw [zn _ (le_of_not_gt ha),zero_mul]
  have hi : Integrable (stripProduct n p (r-h)) :=
    (integrableOn_iff_integrable_of_support_subset
      (fun x hx => Classical.byContradiction fun hn => hx (hz x hn))).mp
        ((hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
  have he : slice (tensor n p (cubic h)) (r-h) =
      (∫ x, stripProduct n p (r-h) x)/r^3 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← integral_div,slice]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x _ => ?_)
    simp only [tensor,cubic,stripProduct,add_sub_cancel,sub_add_cancel,mul_one_div]
  rw [he,intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_of_le (sub_le_sub_left hab z)]
  exact div_le_div_of_nonneg_right (setIntegral_le_integral hi
    (Eventually.of_forall fun x => mul_nonneg (nn x) (np _))) (by positivity)

end DeGregorio.Local

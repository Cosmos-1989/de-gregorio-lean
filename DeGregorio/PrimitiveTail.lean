module
public import DeGregorio.SymmetricBand
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Dirichlet's estimate for a bounded primitive

If $|A|\le M$, the derivative of $(A-M)/t$ dominates $A'/t$
on the positive ray. This gives the tail bound directly.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

theorem primitive_upper {A d : ℝ → ℝ} {M a b : ℝ}
    (hc : Continuous d) (hd : ∀ t, HasDerivAt A (d t) t) (hm : ∀ t, |A t| ≤ M)
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, d t / t) ≤ 2*M/a := by
  have hA : Continuous A := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hn (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  let G := fun t => d t / t + (M-A t)/t^2
  have hu : ContinuousOn (fun t => d t / t) (uIcc a b) :=
    hc.continuousOn.div continuousOn_id hn
  have hv : ContinuousOn G (uIcc a b) :=
    hu.add ((continuous_const.sub hA).continuousOn.div (continuous_id.pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (hn t ht)))
  have he (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun u => (A u-M)/u) (G t) t := by
    have ht' := hn t ht
    refine (((hd t).sub_const M).div (hasDerivAt_id' t) ht').congr_deriv ?_
    dsimp only [G]
    field_simp
    ring
  have hi := intervalIntegral.integral_mono_on hab (hu.intervalIntegrable (μ := volume))
    (hv.intervalIntegrable) (fun t _ => le_add_of_nonneg_right
      (div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (hm t))) (sq_nonneg _)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he hv.intervalIntegrable] at hi
  refine hi.trans ?_
  have hle := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((le_abs_self _).trans (hm b))) (ha.trans_le hab).le
  have hw := div_le_div_of_nonneg_right
    (show -(2*M) ≤ A a-M by linarith [(abs_le.mp (hm a)).1]) ha.le
  rw [neg_div] at hw
  linarith only [hle,hw]

theorem primitive_tail {A d : ℝ → ℝ} {M a b : ℝ}
    (hc : Continuous d) (hd : ∀ t, HasDerivAt A (d t) t) (hm : ∀ t, |A t| ≤ M)
    (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, d t / t| ≤ 2*M/a := by
  refine abs_le.mpr ⟨?_,primitive_upper hc hd hm ha hab⟩
  have he := primitive_upper (A := fun t => -A t) (d := fun t => -d t) hc.neg
    (fun t => (hd t).neg) (fun t => (abs_neg _).le.trans (hm t)) ha hab
  simp only [neg_div,intervalIntegral.integral_neg] at he
  exact neg_le.mp he

end DeGregorio.Line

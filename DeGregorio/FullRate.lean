module
public import DeGregorio.FullSignal
public import DeGregorio.HardyStatement
public import DeGregorio.FisherInteraction

/-! # The derivative and antiderivative of the full-moment balance -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def balance (w X : Field) (c : ℝ) (Z : Finset ℝ) (t : ℝ) :=
  total w X c t - 3/4 * ∑ i ∈ Z, Moment.value (w t) (X t i)

def drift (w u X : Field) (c : ℝ) (Z : Finset ℝ) (t : ℝ) :=
  rate (w t) (dx u t) (X t c) -
    3/4 * ∑ i ∈ Z, (flux (w t) (u t) (X t i) + work (w t) (u t) (X t i))

variable {w u X : Field} {T c K₀ K₁ z t : ℝ} {Z : Finset ℝ}
    (h : RegularFlow w u X T) (hz : ∀ i ∈ Z, w 0 i = 0)
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)

include h hz

theorem drift_cont (c : ℝ) : ContinuousOn (drift w u X c Z) (Icc 0 T) := by
  apply ContinuousOn.sub (h.rate_cont c)
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  exact fun i hi => (flux_cont h i).continuousOn.add (work_cont h (hz i hi))

include hc

theorem balance_deriv (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (balance w X c Z) (drift w u X c Z t) (Icc 0 T) t := by
  refine (h.fisher_derivWithin hc ht).fun_sub ((HasDerivWithinAt.fun_sum ?_).const_mul _)
  intro i hi
  exact (Moment.value_deriv (h.holds t ht)
    (((h.shrink ht).zero_iff i).mpr (hz i hi))).hasDerivWithinAt

theorem drift_integral :
    (∫ t in (0:ℝ)..T, drift w u X c Z t) = balance w X c Z T - balance w X c Z 0 := by
  have he {t : ℝ} (ht : t ∈ Icc 0 T) := balance_deriv h hz hc ht
  have hi := (drift_cont h hz c).intervalIntegrable_of_Icc (μ:=volume) h.time
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.time ?_ ?_ hi
  · exact fun _ ht => (he ht).continuousWithinAt
  intro t ht
  exact (he (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end DeGregorio.Crossing

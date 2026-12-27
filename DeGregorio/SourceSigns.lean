module
public import DeGregorio.SourceCost
public import DeGregorio.BandFormula

/-! # Splitting the two signs and reflecting the outgoing contribution -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux
open Line

def reflect (f : ℝ → ℝ) (x : ℝ) := f (-x)

theorem signed_parts (f : ℝ → ℝ) :
    (fun x => positivePart f x - negativePart f x) = f := by
  funext x
  simp only [positivePart,negativePart]
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem band_reflect (f : ℝ → ℝ) (x b : ℝ) : Line.band (reflect f) b x = -Line.band f b (-x) := by
  unfold Line.band
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [delta,reflect]
  rw [neg_add,show -(x-t) = -x+t by ring,← neg_sub,neg_div,← sub_eq_add_neg (-x) t]

namespace Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem reversed : Test (reflect f) P := by
  refine ⟨h.cont.comp continuous_neg,fun x => ?_,h.nonneg,fun x => h.bound _,fun x y => ?_⟩
  · rw [reflect,reflect,neg_add,← sub_eq_add_neg,h.periodic.sub_eq]
  refine (h.lip (-x) (-y)).trans_eq ?_
  rw [neg_sub_neg,abs_sub_comm]

theorem opposite : Test (fun x => -f x) P := by
  refine ⟨h.cont.neg,fun x => congrArg Neg.neg (h.periodic x),h.nonneg,
    fun x => (abs_neg _).le.trans (h.bound x),fun x y => ?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.lip x y

theorem positive : Test (positivePart f) P := by
  refine ⟨h.cont.max continuous_const,fun x => congrArg (max · 0) (h.periodic x),
    h.nonneg,fun x => ?_,fun x y => (abs_max_sub_max_le_abs ..).trans (h.lip x y)⟩
  rw [positivePart,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans (h.bound _)) h.nonneg

theorem negative : Test (negativePart f) P := h.opposite.positive

theorem split_transform :
    periodicH f = fun x => periodicH (positivePart f) x - periodicH (negativePart f) x := by
  have he := h.positive.periodicH_hilbert.sub h.negative.periodicH_hilbert
    h.positive.cont h.positive.periodicH_cont h.negative.cont h.negative.periodicH_cont
  rw [signed_parts] at he
  exact (h.identify (h.positive.periodicH_cont.sub h.negative.periodicH_cont)
    (h.positive.periodicH_periodic.sub h.negative.periodicH_periodic) he).symm

theorem reverse_transform (x : ℝ) :
    periodicH (reflect f) x = -periodicH f (-x) := by
  have he : transform (reflect f) x = -transform f (-x) :=
    tendsto_nhds_unique (h.reversed.transform_limit x) ((h.transform_limit (-x)).neg.congr
      fun b => (band_reflect f x b).symm)
  rw [periodicH,periodicH,he,mul_neg]

theorem reverse_bracket (x r : ℝ) :
    bracket (periodicH (reflect f)) (-x-r) r = -bracket (periodicH f) x r := by
  have he : periodicH (reflect f) = fun y => -periodicH f (-y) := funext h.reverse_transform
  rw [he,bracket,bracket,sub_add_cancel,neg_neg,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg,neg_neg,show -(-x-r) = x+r by ring]
  ring

end Test
end DeGregorio.Flux

module
public import DeGregorio.AssignedRay

/-! # Summing the capped integrals on the disjoint physical intervals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Moment


namespace Division
variable {ι : Type*} (d : Division ι) {f : ℝ → ℝ} {B c : ℝ}

theorem cap_pair (hf : SmoothDatum f) (hb : 0 ≤ B) (i : ι) :
    (∫ r in (0:ℝ)..d.length (-1) i, capped (oriented (-1) f (d.mid i)) B r) +
    (∫ r in (0:ℝ)..d.length 1 i, capped (oriented 1 f (d.mid i)) B r) =
    ∫ x in d.lo i..d.hi i, capped f B x := by
  rw [Hardy.cap_eq hf left,Hardy.cap_eq hf right]
  simp only [length,ite_true,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),one_mul,neg_one_mul,
    ← sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_sub_left,intervalIntegral.integral_comp_add_left,
    sub_zero,add_zero,sub_sub_cancel,add_sub_cancel,
    intervalIntegral.integral_add_adjacent_intervals (capped_int hf.1.continuous hb (d.lower i).le)
      (capped_int hf.1.continuous hb (d.upper i).le)]

theorem disjoint_sum [Fintype ι] (hn : ∀ x, 0 ≤ f x)
    (hi : IntervalIntegrable f volume d.start (d.start+2*π)) :
    (∑ i, ∫ x in d.lo i..d.hi i, f x) ≤ ∫ x in d.start..d.start+2*π, f x := by
  let s := fun i => Ioo (d.lo i) (d.hi i)
  have ht : d.start ≤ d.start+2*π := le_add_of_nonneg_right two_pi_pos.le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hi
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) :=
    fun _ _ hn => disjoint_left.mpr fun _ hx hy => hn (d.unique hx hy)
  have hc (i : ι) : s i ⊆ Ioc d.start (d.start+2*π) :=
    fun _ h => ⟨(d.first i).trans_lt h.1,h.2.le.trans (d.last i)⟩
  have he (i : ι) : (∫ x in d.lo i..d.hi i, f x) = ∫ x in s i, f x := by
    rw [intervalIntegral.integral_of_le ((d.lower i).trans (d.upper i)).le,integral_Ioc_eq_integral_Ioo]
  simp_rw [he]
  rw [← integral_iUnion_fintype (s:=s) (fun _ => measurableSet_Ioo) hd
    (fun i => hi.mono_set (hc i)),intervalIntegral.integral_of_le ht]
  exact setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall
    fun _ hx => iUnion_subset hc hx)

theorem cap_budget [Fintype ι] (hf : SmoothDatum f) (hp : Flux.Profile f B) (hc : f c = 0) :
    (∑ i, ∫ x in d.lo i..d.hi i, capped f B x) ≤ budget f B c := by
  have hh := d.disjoint_sum (capped_nonneg f hp.pos.le)
    (capped_int hf.1.continuous hp.pos.le (le_add_of_nonneg_right two_pi_pos.le))
  rw [(capped_periodic hf.2 B).intervalIntegral_add_eq d.start c] at hh
  exact hh.trans (capped_budget hf hp hc)

end Division
end DeGregorio.Local

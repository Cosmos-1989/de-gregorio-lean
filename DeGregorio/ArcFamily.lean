module
public import DeGregorio.PrincipalArcs
public import DeGregorio.FisherLimit
public import DeGregorio.SlopeEntropy

/-!
# The countable family of sign arcs

Choose representatives by the left endpoint. No restriction on the
cut is needed for summability. If the cut is a root, all right
endpoints lie in the same closed period.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

abbrev Arcs (f : ℝ → ℝ) (c : ℝ) :=
  {z : ℝ × ℝ // SignArc f z.1 z.2 ∧ z.1 ∈ Ico c (c+2*π)}

variable {f : ℝ → ℝ} {c : ℝ}

theorem left_inj : Function.Injective (fun z : Arcs f c => z.val.1) := by
  rintro ⟨⟨l,r⟩,a,ha⟩ ⟨⟨m,n⟩,b,hb⟩ (h : l = m)
  subst m
  have he : r = n := a.same_left b
  subst n
  rfl

theorem right_inj : Function.Injective (fun z : Arcs f c => z.val.2) := by
  rintro ⟨⟨l,r⟩,a,ha⟩ ⟨⟨m,n⟩,b,hb⟩ (h : r = n)
  subst n
  have he : l = m := a.same_right b
  subst m
  rfl

def interior (z : Arcs f c) := Ioo z.val.1 z.val.2

theorem disjoint : Pairwise (Function.onFun Disjoint (interior (f := f) (c := c))) := by
  intro z t h
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne (right_inj.ne h) with he|he
  · exact (not_lt_of_ge (z.property.1.ordered t.property.1 he)) (hy.1.trans hx.2)
  exact (not_lt_of_ge (t.property.1.ordered z.property.1 he)) (hx.1.trans hy.2)

theorem right_bound (hf : Function.Periodic f (2*π)) (z : Arcs f c) :
    z.val.2 ∈ Icc c (c+4*π) :=
  ⟨z.property.2.1.trans z.property.1.length.le,
    by linarith [z.property.2.2,z.property.1.size hf]⟩

theorem right_period (hf : Function.Periodic f (2*π)) (hc : f c = 0) (z : Arcs f c) :
    z.val.2 ≤ c+2*π :=
  le_of_not_gt fun h =>
    z.property.1.interior _ ⟨z.property.2.2,h⟩ ((hf c).trans hc)

theorem length_sum (hf : Function.Periodic f (2*π)) (c : ℝ) :
    Summable (fun z : Arcs f c => z.val.2 - z.val.1) := by
  apply summable_of_sum_le (fun z => sub_nonneg.mpr z.property.1.length.le)
    (c := volume.real (Icc c (c+4*π)))
  intro s
  have hd : (↑s : Set (Arcs f c)).PairwiseDisjoint interior :=
    fun _ _ _ _ h => disjoint h
  have he (z : Arcs f c) : z.val.2 - z.val.1 = volume.real (interior z) := by
    rw [interior,volume_real_Ioo,max_eq_left (sub_nonneg.mpr z.property.1.length.le)]
  simp_rw [he]
  rw [← measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
    (fun _ _ => by unfold interior; finiteness)]
  refine measureReal_mono ?_
  intro x hx
  obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp hx
  exact ⟨z.property.2.1.trans hz.1.le,hz.2.le.trans (right_bound hf z).2⟩

theorem countable_arcs (hf : Function.Periodic f (2*π)) (c : ℝ) :
    Countable (Arcs f c) :=
  countable_univ_iff.mp <| (length_sum hf c).countable_support.mono
    fun z _ => (sub_pos.mpr z.property.1.length).ne'

theorem endpoints_sum (hf : SmoothDatum f) (c : ℝ) :
    Summable (fun z : Arcs f c => entropy |deriv f z.val.1| + entropy |deriv f z.val.2|) := by
  have hl := (entropy_sum hf (a := c) (b := c+2*π) (le_add_of_nonneg_right two_pi_pos.le)
    Ico_subset_Icc_self).comp_injective (left_inj (f := f) (c := c))
  have hr := (entropy_sum hf (a := c) (b := c+4*π) (by linarith [pi_pos])
    (Subset.refl _)).comp_injective (right_inj (f := f) (c := c))
  apply (hl.add hr).congr
  intro z
  simp [Function.comp,weight,z.property.2,z.property.1.left,z.property.1.right,(right_bound hf.2 z).1,(right_bound hf.2 z).2]

end DeGregorio.Fisher

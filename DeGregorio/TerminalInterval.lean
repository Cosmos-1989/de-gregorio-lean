module
public import DeGregorio.Restart

/-! # A maximal forward interval if regularity fails -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Patch
open Galerkin Sobolev

theorem terminal_of_missed {f : ℝ → ℝ} (hf : SmoothDatum f) {b : ℝ} (hb : 0 ≤ b)
    (e : ∀ q : Patch f, ¬ q.covers b) : ∃ w u T, Terminal f w u T := by
  obtain ⟨p,_,_⟩ := patch hf le_rfl
  let A := Set.range (fun q : Patch f => q.right)
  let T := sSup A
  have hne : A.Nonempty := ⟨p.right,p,rfl⟩
  have hbd : BddAbove A := by
    refine ⟨b,?_⟩
    rintro _ ⟨q,rfl⟩
    exact le_of_not_gt fun eq => e q ⟨q.around.1.trans_le hb,eq⟩
  have hu (q : Patch f) : q.right ≤ T := le_csSup hbd ⟨q,rfl⟩
  have ht : 0 < T := p.around.2.trans_le (hu p)
  have ex (t : ℝ) : ∃ q : Patch f, t ∈ Ico 0 T → q.covers t := by
    by_cases hm : t ∈ Ico 0 T
    · obtain ⟨_,⟨q,rfl⟩,hq⟩ := exists_lt_of_lt_csSup hne hm.2
      exact ⟨q,fun _ => ⟨q.around.1.trans_le hm.1,hq⟩⟩
    · exact ⟨p,fun ht => (hm ht).elim⟩
  choose q hq using ex
  refine ⟨fun t => (q t).w t,fun t => (q t).u t,T,ht,?_,hu⟩
  intro t hm
  refine ⟨q t,hq t hm,?_⟩
  intro s hs
  exact (q t).agree (q s) ⟨(q t).around.1.trans_le hs.1,hs.2.trans_lt (hq t hm).2⟩
    (hq s ⟨hs.1,hs.2.trans_lt hm.2⟩)

theorem terminal_of_failure (h : ¬ GlobalRegularity) :
    ∃ f w u T, SmoothDatum f ∧ Terminal f w u T := by
  rw [regularity_iff_finite_forward,FiniteForwardExistence] at h
  push Not at h
  obtain ⟨f,hf,b,hb,e⟩ := h
  obtain ⟨w,u,T,ht⟩ := terminal_of_missed hf hb e
  exact ⟨f,w,u,T,hf,ht⟩

theorem regularity_of_bound
    (h : ∀ f w u T, SmoothDatum f → Forward f w u T → 0 < T →
      ∃ B : ℝ, ∀ t ∈ Ico 0 T, square (w t) ≤ B) :
    GlobalRegularity := by
  by_contra hf
  obtain ⟨f,w,u,T,hd,ht⟩ := terminal_of_failure hf
  obtain ⟨B,hB⟩ := h f w u T hd ht.solve ht.time
  obtain ⟨t,hm,_,hb⟩ := ht.blowup one_pos B
  exact hb.not_ge (hB t hm)

end DeGregorio.Patch

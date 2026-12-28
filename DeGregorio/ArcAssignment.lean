module
public import DeGregorio.MixedFlow

/-! # Unique assignment of each entire principal arc, including its endpoints -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Crossing


open scoped ContDiff

theorem unique_assignment (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E) (hn : (retained f E).Nonempty) :
    ∃ a ∈ retained f E, orientation f E a = -1 ∧
    ∃ Z : Finset ℝ, ∃ L R : ↥Z → ℝ,
      (∀ x, x ∈ Z ↔ x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1) ∧
      (∀ i : ↥Z, L i ∈ retained f E ∧ R i ∈ retained f E ∧
        a ≤ L i ∧ L i < (i:ℝ) ∧ (i:ℝ) < R i ∧ R i ≤ a+2*π) ∧
      (∀ i j : ↥Z, (i:ℝ) < j → R i ≤ L j) ∧
      ∀ l r, (l,r) ∈ incident f E → l ∈ Ico a (a+2*π) →
        ∃! i : ↥Z, (L i ≤ l ∧ r ≤ (i:ℝ) ∧ ∀ t ∈ Ioo l r, f t < 0) ∨
          ((i:ℝ) ≤ l ∧ r ≤ R i ∧ ∀ t ∈ Ioo l r, 0 < f t) := by
  have h : Pattern f E := ⟨⟨hf,hp⟩,hs,he⟩
  obtain ⟨a,ha,h₀⟩ := h.cut hn
  have p : Cycle f E a := ⟨h,ha,h₀⟩
  refine ⟨a,ha,h₀,p.up,p.left,p.right,fun _ => p.mark,fun i =>
    ⟨(p.leading i).left,(p.trailing i).right,p.first i,(p.leading i).lt,
    (p.trailing i).lt,p.last i⟩,fun _ _ e => p.order e,?_⟩
  intro l r hg hm
  have hc : SignArc f l r := hg.1
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hc.length
  have hr : r ≤ a+2*π := by
    by_contra! hv
    exact hc.interior _ ⟨hm.2,hv⟩ (endpoint_zero p.finish.1)
  have hl : x ∈ Ioo a (a+2*π) := ⟨hm.1.trans_lt hx.1,hx.2.trans_le hr⟩
  obtain ⟨i,hi⟩ := p.assign hl ⟨l,r,hg,hx⟩
  have sub (z : ℝ) (hz : z ∈ retained f E) (hv : z < x) : z ≤ l := by
    by_contra! ht
    exact hc.interior _ ⟨ht,hv.trans hx.2⟩ (endpoint_zero hz.1)
  have hi' : x ∈ Ioo (p.left i) (p.right i) := by
    rcases hi with ht|ht
    · exact ⟨ht.1,ht.2.trans (p.trailing i).lt⟩
    exact ⟨(p.leading i).lt.trans ht.1,ht.2⟩
  refine ⟨i,?_,?_⟩
  · rcases hi with ht|ht
    · have h₁ := sub _ (p.leading i).left ht.1
      have h₂ := (hc.above (endpoint_zero (p.kept i).1) hx).mp ht.2
      exact .inl ⟨h₁,h₂,fun t hv => p.negative i (Ioo_subset_Ioo h₁ h₂ hv) ⟨l,r,hg,hv⟩⟩
    have h₁ := sub _ (p.kept i) ht.1
    have h₂ := (hc.above (endpoint_zero (p.trailing i).right.1) hx).mp ht.2
    exact .inr ⟨h₁,h₂,fun t hv => p.positive i (Ioo_subset_Ioo h₁ h₂ hv) ⟨l,r,hg,hv⟩⟩
  intro j hj
  apply p.unique _ hi'
  rcases hj with hj|hj
  · exact Ioo_subset_Ioo hj.1 (hj.2.1.trans (p.trailing j).lt.le) hx
  exact Ioo_subset_Ioo ((p.leading j).lt.le.trans hj.1) hj.2.1 hx

end DeGregorio.Local

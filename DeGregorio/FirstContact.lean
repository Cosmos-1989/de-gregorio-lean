module
public import DeGregorio.Interval

/-! # A first-contact principle on a rectangle -/

@[expose] public section
open Set
namespace DeGregorio

theorem first_contact {a b T : ℝ} {f : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry f))
    (hi : ∀ x ∈ Icc a b, 0 < f 0 x)
    (hs : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, ∀ x ∈ Icc a b, 0 ≤ f s x) →
      ∀ x ∈ Icc a b, 0 < f t x) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, 0 < f t x := by
  intro t ht x hx
  by_contra! he
  let B := (Icc 0 T ×ˢ Icc a b) ∩ {p | Function.uncurry f p ≤ 0}
  have hb : B.Nonempty := ⟨(t,x), ⟨ht,hx⟩, he⟩
  have hk : IsCompact B :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hc continuous_const)
  obtain ⟨⟨s,y⟩, ⟨⟨hst,hy⟩,hbad⟩, hmin⟩ :=
    hk.exists_isMinOn hb (continuous_fst.continuousOn)
  change s ∈ Icc (0 : ℝ) T at hst
  change f s y ≤ 0 at hbad
  have hp : 0 < s := hst.1.lt_of_ne (by
    intro h
    exact (not_le.mpr (hi y hy)) (h.symm ▸ hbad))
  apply (not_le.mpr (hs s hst _ y hy)) hbad
  intro r hr z hz
  have cf : Continuous (fun v => f v z) := hc.comp (continuous_id.prodMk continuous_const)
  have ha : Ico 0 s ⊆ {v | 0 ≤ f v z} := by
    intro v hv
    change 0 ≤ f v z
    by_contra! hn
    exact hv.2.not_ge (isMinOn_iff.mp hmin (v,z)
      ⟨⟨⟨hv.1, hv.2.le.trans hst.2⟩, hz⟩, hn.le⟩)
  apply closure_minimal ha (isClosed_le continuous_const cf)
  rwa [closure_Ico hp.ne]

end DeGregorio

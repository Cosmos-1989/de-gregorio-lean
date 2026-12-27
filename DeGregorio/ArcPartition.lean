module
public import DeGregorio.ArcFamily

/-!
# Integration over the nonzero set

Cut a period at a root. A continuous function has a last root before
each nonzero point and a first root after it. This gives an integral
decomposition even when the zero set has positive measure.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio
variable {f : ℝ → ℝ} {c x d : ℝ}

theorem enclosing_arc (hf : Continuous f) (hc : f c = 0) (hd : f d = 0)
    (hx : x ∈ Ioo c d) (hn : f x ≠ 0) :
    ∃ l r, c ≤ l ∧ r ≤ d ∧ SignArc f l r ∧ x ∈ Ioo l r := by
  have hz : IsClosed {z | f z = 0} := isClosed_eq hf continuous_const
  obtain ⟨l,⟨hl,hfl⟩,hml⟩ :=
    (isCompact_Icc.inter_right hz).exists_isMaxOn
      (show (Icc c x ∩ {z | f z = 0}).Nonempty from ⟨c,⟨le_rfl,hx.1.le⟩,hc⟩)
      continuousOn_id
  obtain ⟨r,⟨hr,hfr⟩,hmr⟩ :=
    (isCompact_Icc.inter_right hz).exists_isMinOn
      (show (Icc x d ∩ {z | f z = 0}).Nonempty from ⟨d,⟨hx.2.le,le_rfl⟩,hd⟩)
      continuousOn_id
  have h₁ := lt_of_le_of_ne hl.2 (show l ≠ x from fun h => hn (h ▸ (show f l = 0 from hfl)))
  have h₂ := lt_of_le_of_ne hr.1 (show x ≠ r from fun h => hn (h.symm ▸ (show f r = 0 from hfr)))
  refine ⟨l,r,hl.1,hr.2,⟨h₁.trans h₂,hfl,hfr,?_⟩,h₁,h₂⟩
  intro y hy hfy
  rcases le_total y x with h|h
  · exact hy.1.not_ge (hml (show y ∈ Icc c x ∩ {z | f z = 0} from
      ⟨⟨hl.1.trans hy.1.le,h⟩,hfy⟩))
  exact hy.2.not_ge (hmr (show y ∈ Icc x d ∩ {z | f z = 0} from
    ⟨⟨h,hy.2.le.trans hr.2⟩,hfy⟩))

namespace Fisher
variable (hf : Continuous f) (hp : Function.Periodic f (2*π)) (hc : f c = 0)
include hf hp hc

theorem covers : (⋃ z : Arcs f c, interior z) = {x ∈ Ioo c (c+2*π) | f x ≠ 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact ⟨⟨z.property.2.1.trans_lt hz.1,hz.2.trans_le (right_period hp hc z)⟩,
      z.property.1.interior x hz⟩
  rintro ⟨hx,hn⟩
  obtain ⟨l,r,hl,hr,a,he⟩ := enclosing_arc hf hc ((hp c).trans hc) hx hn
  exact mem_iUnion.mpr ⟨⟨(l,r),a,hl,he.1.trans hx.2⟩,he⟩

theorem sum_integrals {g : ℝ → ℝ} (hi : IntervalIntegrable g volume c (c+2*π))
    (hz : ∀ x, f x = 0 → g x = 0) :
    HasSum (fun z : Arcs f c => ∫ x in z.val.1..z.val.2, g x) (∫ x in c..(c+2*π), g x) := by
  have := countable_arcs hp c
  have he := covers hf hp hc
  have hs : (⋃ z : Arcs f c, interior z) ⊆ Ioo c (c+2*π) :=
    he ▸ fun _ hx => hx.1
  have hle := le_add_of_nonneg_right (a := c) two_pi_pos.le
  have hgi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi
  have hsum := hasSum_integral_iUnion (fun _ => measurableSet_Ioo) disjoint
    (hgi.mono_set (hs.trans Ioo_subset_Ioc_self))
  have hv (z : Arcs f c) : (∫ x in z.val.1..z.val.2, g x) = ∫ x in interior z, g x := by
    rw [intervalIntegral.integral_of_le z.property.1.length.le,integral_Ioc_eq_integral_Ioo]
    rfl
  simp_rw [hv]
  rw [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hs]
  · exact hsum
  intro x h
  exact hz x (by by_contra hn; exact h.2 (he.symm ▸ (show x ∈ {x ∈ Ioo c (c+2*π) |
    f x ≠ 0} from ⟨h.1,hn⟩)))

end Fisher
end DeGregorio

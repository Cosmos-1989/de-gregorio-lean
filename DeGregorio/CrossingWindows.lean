module
public import DeGregorio.SlopeTruncation
public import DeGregorio.LobeEstimates

/-! # Locating the unique large crossing in a forward window -/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flux

def CopyOf (a z : ℝ) := z = a ∨ z = a + 2*π

theorem CopyOf.eval {a z : ℝ} (h : CopyOf a z) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2*π)) : f z = f a := by
  rcases h with h|h
  · rw [h]
  · rw [h, hf]

theorem CopyOf.unique {a b z : ℝ} (h : CopyOf a z) (k : CopyOf b z)
    (ha : a ∈ Ico 0 (2*π)) (hb : b ∈ Ico 0 (2*π)) : a = b := by
  rcases h with h|h <;> rcases k with k|k <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem Hit.copy {a x r : ℝ} (h : Hit a r x) (hr : 0 < r) (hp : r ≤ 2*π) :
    ∃ z ∈ Ioo x (x+r), CopyOf a z ∧ wrapped a r x = (z-x)*(x+r-z) := by
  rcases h with h|h
  · refine ⟨a, h, Or.inl rfl, ?_⟩
    rw [wrapped, bump_eq (Ioo_subset_Icc_self h), bump_zero hr.le
      (show a+2*π ∉ Ioo x (x+r) from fun h' => by linarith [h.1,h'.2]), add_zero]
  · refine ⟨a+2*π, h, Or.inr rfl, ?_⟩
    rw [wrapped, bump_eq (Ioo_subset_Icc_self h), bump_zero hr.le
      (show a ∉ Ioo x (x+r) from fun h' => by linarith [h.2,h'.1]), zero_add]

theorem copy_exists {x r z : ℝ} (hx : x ∈ Icc 0 (2*π)) (hp : r ≤ 2*π) (hz : z ∈ Ioo x (x+r)) :
    ∃ a ∈ Ico 0 (2*π), CopyOf a z ∧ Hit a r x := by
  rcases lt_or_ge z (2*π) with he|he
  · exact ⟨z, ⟨hx.1.trans hz.1.le,he⟩, Or.inl rfl, Or.inl hz⟩
  exact ⟨z-2*π, ⟨sub_nonneg.mpr he,by linarith [hx.2,hz.2]⟩, Or.inr (sub_add_cancel z _).symm,
    Or.inr (by rwa [sub_add_cancel])⟩

namespace Profile
variable {f : ℝ → ℝ} {B r x a b : ℝ} (h : Profile f B)
include h

theorem unique_large (hr : 0 < r) (hp : r ≤ 2*π)
    (ha : B*r < slope f a) (hb : B*r < slope f b)
    (h₁ : Hit a r x) (h₂ : Hit b r x) : a = b := by
  obtain ⟨y,hy,cy,_⟩ := h₁.copy hr hp
  obtain ⟨z,hz,cz,_⟩ := h₂.copy hr hp
  obtain ⟨ma,fa,da⟩ := slope_positive ((mul_pos h.pos hr).trans ha)
  obtain ⟨mb,fb,db⟩ := slope_positive ((mul_pos h.pos hr).trans hb)
  have fy := (cy.eval h.periodic).trans fa
  have fz := (cz.eval h.periodic).trans fb
  have hl : B*r < |deriv f y| := by
    rw [cy.eval (periodic_deriv h.periodic),da,abs_neg,abs_of_nonneg (slope_bounds _ _).1]
    exact ha
  rcases lt_trichotomy y z with he|he|he
  · exact (hl.not_ge ((h.gap fy fz he).2.trans (mul_le_mul_of_nonneg_left
      (by linarith [hy.1,hz.2]) h.pos.le))).elim
  · subst z
    exact cy.unique cz ma mb
  exact (hl.not_ge ((h.gap fz fy he).1.trans (mul_le_mul_of_nonneg_left
    (by linarith [hz.1,hy.2]) h.pos.le))).elim

theorem miss {s : Finset ℝ} (hs : largeSet f B r s) (hr : 0 < r) (hp : r ≤ 2*π)
    (hx : x ∈ Icc 0 (2*π)) (he : ∀ a ∈ s, ¬Hit a r x) : pair f r x ≤ 4*B^2*r^4 := by
  have hn : 0 ≤ 4*B^2*r^4 := by positivity
  rcases le_or_gt (f x) 0 with hl|hl
  · rwa [pair,max_eq_right hl,zero_mul]
  rcases le_or_gt 0 (f (x+r)) with hu|hu
  · rwa [pair,max_eq_right (neg_nonpos.mpr hu),mul_zero]
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' (le_add_of_nonneg_right hr.le)
    h.diff.continuous.continuousOn (show (0 : ℝ) ∈ Icc (f (x+r)) (f x) from ⟨hu.le,hl.le⟩)
  have hc : z ∈ Ioo x (x+r) :=
    ⟨hz.1.lt_of_ne (by rintro rfl; exact hl.ne' hzero),
      hz.2.lt_of_ne (by rintro rfl; exact hu.ne hzero)⟩
  have hm : max (-deriv f z) 0 ≤ B*r := by
    obtain ⟨a,ha,ca,hit⟩ := copy_exists hx hp hc
    have he' := le_of_not_gt (mt (hs a).mpr (fun h' => he a h' hit))
    have hf := (ca.eval h.periodic).symm.trans hzero
    rwa [slope, ite_eq_left ⟨ha,hf⟩, ← ca.eval (periodic_deriv h.periodic)] at he'
  obtain ⟨h₁,h₂⟩ := h.lobe hc hzero
  exact small_product h₁ h₂ (le_max_right _ _) (le_max_right _ _) h.pos.le hr.le hm
    ⟨sub_nonneg.mpr hc.1.le,by linarith [hc.2]⟩
    ⟨sub_nonneg.mpr hc.2.le,by linarith [hc.1]⟩

end Profile
end DeGregorio.Flux

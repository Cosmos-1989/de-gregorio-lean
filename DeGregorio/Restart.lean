module
public import DeGregorio.Splice
public import DeGregorio.LocalStatement

/-! # An explicit continuation criterion from a late regular slice -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Patch
open Galerkin Sobolev

variable {f : ℝ → ℝ}

theorem extend (p : Patch f) {a : ℝ} (ha : p.covers a) (h₀ : 0 ≤ a)
    {B : ℝ} (hb : square (p.w a) ≤ B) :
    ∃ q : Patch f, q.left = p.left ∧ q.right = a + radius B ∧
      ∀ t ≤ a, q.w t = p.w t ∧ q.u t = p.u t := by
  obtain ⟨r,_,hr⟩ := patch (p.valid a ha).w_data hb
  refine ⟨p.join r ha h₀,rfl,?_,?_⟩
  · change a+r.right = _
    rw [hr]
  intro t ht
  simp only [join,splice,ite_eq_left ht,and_self]

/-- A family of patches with a common initial value, arbitrarily close to the endpoint. -/
def Forward (f : ℝ → ℝ) (w u : Field) (T : ℝ) :=
  ∀ t ∈ Ico 0 T, ∃ p : Patch f, p.covers t ∧
    ∀ s ∈ Icc 0 t, p.w s = w s ∧ p.u s = u s

structure Terminal (f : ℝ → ℝ) (w u : Field) (T : ℝ) : Prop where
  time : 0 < T
  solve : Forward f w u T
  obstruction : ∀ p : Patch f, p.right ≤ T

namespace Terminal
variable {w u : Field} {T : ℝ} (h : Terminal f w u T)
include h

theorem initial : w 0 = f := by
  obtain ⟨p,_,e⟩ := h.solve 0 ⟨le_rfl,h.time⟩
  exact (e 0 ⟨le_rfl,le_rfl⟩).1.symm.trans p.initial

theorem lower {a : ℝ} (ha : a ∈ Ico 0 T) {B : ℝ} (hb : square (w a) ≤ B) :
    a + radius B ≤ T := by
  obtain ⟨p,hp,e⟩ := h.solve a ha
  rw [← (e a (right_mem_Icc.mpr ha.1)).1] at hb
  obtain ⟨q,_,eq,_⟩ := p.extend hp ha.1 hb
  rw [← eq]
  exact h.obstruction q

theorem blowup {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ t ∈ Ico 0 T, T-δ < t ∧ B < square (w t) := by
  let ε := min δ (min T (radius (max B 0)))
  have he : 0 < ε := lt_min hδ (lt_min h.time (radius_pos (le_max_right _ _)))
  have ed : ε ≤ δ := min_le_left _ _
  have et : ε ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have er : ε ≤ radius (max B 0) := (min_le_right _ _).trans (min_le_right _ _)
  have hm : T-ε/2 ∈ Ico 0 T := ⟨by linarith,by linarith⟩
  refine ⟨T-ε/2,hm,by linarith,?_⟩
  by_contra! hc
  linarith only [h.lower hm (hc.trans (le_max_left B 0)),he,er]

end Terminal
end DeGregorio.Patch

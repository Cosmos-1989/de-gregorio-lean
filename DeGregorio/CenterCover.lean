module
public import DeGregorio.PrincipalCover
public import DeGregorio.Active

/-! # Uniform sign covers up to the open endpoint -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio


open Pieces

def Covered (w X : Field) (T z U : ℝ) (n : ℕ) :=
  ∀ t ∈ Icc 0 T, AtRoot (w t) (X t z) U n

variable {w u X : Field} {T z U t : ℝ} {n : ℕ} {E : Set ℝ}

theorem RegularFlow.covered (h : RegularFlow w u X T) (hz : w 0 z = 0)
    (hs : Gaps.Sparse E) (hu : 0 ≤ U)
    (hb : ∀ x ∈ omitted (w 0) E, ∀ s ∈ Icc 0 T, |w s (X s x)| ≤ U) :
    Covered w X T z U (number (w 0) E z) :=
  fun s ht => principal_cover (h.shrink ht) hz hs (fun x hx => hb x hx s ht) hu

theorem Before.covered (h : Before w u X T) (ht : Short w T) :
    ∃ M, 0 ≤ M ∧ ∀ y ∈ omitted (w 0) (exceptional w X T), ∀ s ∈ Ico 0 T, |w s (X s y)| ≤ M := by
  obtain ⟨M,hM⟩ := h.omitted_bound ht
  exact ⟨max 0 M,le_max_left _ _,fun y hy s hs => (hM y hy s hs).trans (le_max_right _ _)⟩

theorem Segment.covered (p : Segment w u X t) (ht : t ∈ Ico 0 T)
    (hz : w 0 z = 0) (hs : Gaps.Sparse E) (hu : 0 ≤ U)
    (hb : ∀ x ∈ omitted (w 0) E, ∀ s ∈ Ico 0 T, |w s (X s x)| ≤ U) :
    Covered p.W p.Y t z U (number (w 0) E z) := by
  rw [← p.w₀]
  refine p.regular.covered (by rwa [p.w₀]) hs hu ?_
  intro x hx s h'
  rw [p.w₀] at hx
  rw [p.hw s h',p.hx s h']
  exact hb x hx s ⟨h'.1,h'.2.trans_lt ht.2⟩

theorem Before.sign_cover (h : Before w u X T) (ht : Short w T) :
    ∃ M, 0 ≤ M ∧ ∀ z, w 0 z = 0 → ∃ n : ℕ, ∀ s ∈ Ico 0 T,
      AtRoot (w s) (X s z) M n := by
  obtain ⟨M,hm,hb⟩ := h.covered ht
  refine ⟨M,hm,fun z hz => ⟨number (w 0) (exceptional w X T) z,fun s hs => ?_⟩⟩
  obtain ⟨p⟩ := h.segment s hs
  have hu := p.covered hs hz (h.sparse ht) hm hb s (right_mem_Icc.mpr hs.1)
  rwa [p.w_end,p.x_end] at hu

end DeGregorio

module
public import DeGregorio.CenterComparison
public import DeGregorio.Retained
public import DeGregorio.PrincipalCover

/-! # Locating large values on the initial principal arcs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Gaps


def principal (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) :=
  ∃ a b, (a,b) ∈ incident f E ∧ x ∈ Ioo a b

variable {f : ℝ → ℝ}

variable {w u X : Field} {T c z W x y : ℝ} {E : Set ℝ} {Z A : Finset ℝ}
    (h : RegularFlow w u X T) (hs : Gaps.Sparse E)
    (hw : 1 ≤ W) (ho : ∀ v ∈ omitted (w 0) E, |w T (X T v)| ≤ W)

theorem changed (hf : SmoothDatum f) (hs : Sparse E)
    (hx : principal f E x) (hy : principal f E y) (hxy : x < y)
    (hn : Real.sign (f x) ≠ Real.sign (f y)) : ∃ i ∈ retained f E, i ∈ Ioo x y := by
  obtain ⟨a,b,hb,ha⟩ := hx
  obtain ⟨d,e,he,hd⟩ := hy
  have ht := orientation_sum hf hs hb he ha hd hxy
  by_contra! hh
  have hv (z : ℝ) : z ∉ retained f E ∩ Ioo x y := fun g => hh z g.1 g.2
  simp only [hv,ite_false,tsum_zero] at ht
  exact hn (by linarith only [ht])

theorem sign_eq {a b : ℝ} (hh : 0 < a*b) : Real.sign a = Real.sign b := by
  rcases mul_pos_iff.mp hh with h|h
  · rw [sign_of_pos h.1,sign_of_pos h.2]
  rw [sign_of_neg h.1,sign_of_neg h.2]

include h

theorem carried_sign (x : ℝ) : Real.sign (w 0 x) = Real.sign (w T (X T x)) := by
  rw [h.advect]
  rcases lt_trichotomy (w 0 x) 0 with he|he|he
  · rw [sign_of_neg he,sign_of_neg (mul_neg_of_neg_of_pos he (h.jac_pos x))]
  · rw [he,zero_mul]
  rw [sign_of_pos he,sign_of_pos (mul_pos he (h.jac_pos x))]

include hw ho

theorem large_label (hc : w 0 c = 0) (hd : |x-X T c| < 8*π) (hx : W < |w T x|) :
    ∃ a, X T a = x ∧ principal (w 0) E a := by
  obtain ⟨⟨⟨l,r⟩,hp,hb⟩,hl,hr⟩ := Pieces.surrounds h hc ho (zero_le_one.trans hw) hd hx
  obtain ⟨a,rfl⟩ := h.onto x
  refine ⟨a,rfl,l,r,⟨hp,?_⟩,h.increasing.lt_iff_lt.mp hl,h.increasing.lt_iff_lt.mp hr⟩
  exact hb.imp (fun g => g.1) (fun g => g.1)

end DeGregorio.Crossing

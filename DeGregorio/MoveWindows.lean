module
public import DeGregorio.WindowLabels

/-! # The transported labels cover all unbounded contributions -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Gaps

variable {w u X : Field} {T c z W x y : ℝ} {E : Set ℝ} {Z A : Finset ℝ}
    (h : RegularFlow w u X T) (hs : Gaps.Sparse E)
    (hw : 1 ≤ W) (ho : ∀ v ∈ omitted (w 0) E, |w T (X T v)| ≤ W)

variable (p : Windows (w 0) E c Z A)
include p h hs hw ho

theorem Windows.captures (hc : w 0 c = 0) :
    Captures (w T) (X T) Z (X T c) W := by
  intro x hx y hy h₁ h₂
  have hk := pi_pos
  obtain ⟨a,rfl,ha⟩ := large_label h hw ho hc
    (show |x-X T c| < 8*π by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2])
    (by linarith only [h₁,neg_le_abs (w T x)])
  obtain ⟨b,rfl,hb⟩ := large_label h hw ho hc
    (show |y-X T c| < 8*π by rw [abs_lt]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
    (h₂.trans_le (le_abs_self _))
  have hn : Real.sign (w 0 a) ≠ Real.sign (w 0 b) := by
    rw [carried_sign h,carried_sign h b,sign_of_neg (by linarith only [h₁,hw] :
      w T (X T a) < 0),sign_of_pos (by linarith only [h₂,hw] : 0 < w T (X T b))]
    norm_num
  obtain ⟨i,hi,hl,hr⟩ := changed h.profile_initial hs ha hb
    (h.increasing.lt_iff_lt.mp hy.1) hn
  have hb' : b < c+8*π := h.increasing.lt_iff_lt.mp (by
    rw [Pieces.eight h]; linarith [hx.2,hy.2])
  exact ⟨i,p.span i hi ⟨(h.increasing.lt_iff_lt.mp hx.1).le.trans hl.le,
    (hr.trans hb').le⟩,h.increasing hl,h.increasing hr⟩

theorem Windows.separates (hz : ∀ i ∈ E, w 0 i = 0) (i : ℝ) (hi : i ∈ Z) :
    Separates (w T) (X T) A (X T i) W := by
  intro x y hm hr hp hx hy
  rcases p.kinds i hi with hret|he
  · have hc := p.zeros hz i hi
    obtain ⟨a,rfl,ha⟩ := large_label h hw ho hc
      (show |x-X T i| < 8*π by rw [abs_lt]; constructor <;> linarith [hm.1,hm.2,pi_pos]) hx
    obtain ⟨b,rfl,hb⟩ := large_label h hw ho hc
      (show |y-X T i| < 8*π by rw [abs_lt]; constructor <;> linarith [hm.1,hm.2,pi_pos]) hy
    have he : Real.sign (w 0 a) = Real.sign (w 0 b) := by
      rw [carried_sign h,carried_sign h b]
      exact sign_eq hp
    obtain ⟨l,r,hl,ha⟩ := ha
    obtain ⟨d,e,hd,hb⟩ := hb
    obtain ⟨j,hj,hu,hv⟩ := separated h.profile_initial hs hl hd ha hb he hret
      ⟨h.increasing.lt_iff_lt.mp hm.1,h.increasing.lt_iff_lt.mp hm.2⟩
    have h₀ := Pieces.eight h (i-8*π)
    rw [sub_add_cancel] at h₀
    refine ⟨j,p.around i hi j hj ⟨?_,?_⟩,h.increasing hu,h.increasing hv⟩
    · exact (h.increasing.le_iff_le.mp (by linarith [hm.2,pi_pos] :
        X T (i-8*π) ≤ X T a)).trans hu.le
    exact hv.le.trans (h.increasing.le_iff_le.mp (by rw [Pieces.eight h]; linarith [hm.1,pi_pos]))
  exact ⟨i,p.inside i hi he,hm⟩

theorem Windows.selection (hc : w 0 c = 0) (hz : ∀ i ∈ E, w 0 i = 0) :
    Selection (w T) (X T) Z A (X T c) W :=
  ⟨fun i hi => (h.zero_iff i).mpr (p.zeros hz i hi),
    fun i hi => (h.zero_iff i).mpr (hz i (p.active i hi)),p.captures h hs hw ho hc,
    p.separates h hs hw ho hz⟩

end DeGregorio.Crossing

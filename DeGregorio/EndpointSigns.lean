module
public import DeGregorio.PrincipalArcs
public import DeGregorio.GapSum
public import Mathlib.Basic.Real.Sign

/-! # Recovering the sign of a principal arc from its right endpoint -/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio

def rightEnds (f : ℝ → ℝ) (E : Set ℝ) := {b | ∃ a, (a,b) ∈ incident f E}
def arcLeft (f : ℝ → ℝ) (b : ℝ) := sSup {a | SignArc f a b}
def arcSign (f : ℝ → ℝ) (b : ℝ) := Real.sign (f ((arcLeft f b + b) / 2))

def orientation (f : ℝ → ℝ) (E : Set ℝ) (z : ℝ) :=
  (arcSign f (Gaps.successor (rightEnds f E) z) - arcSign f z) / 2

theorem endpoint_zero {f : ℝ → ℝ} {E : Set ℝ} {b : ℝ} (hb : b ∈ rightEnds f E) :
    f b = 0 := by
  obtain ⟨_,h,_⟩ := hb
  exact h.right

namespace SignArc
variable {f : ℝ → ℝ} {a b x y : ℝ} (h : SignArc f a b)
include h

theorem previous : arcLeft f b = a := by
  have hh : IsGreatest {z | SignArc f z b} a :=
    ⟨h, fun _ hz => (SignArc.same_right hz h).le⟩
  exact hh.csSup_eq

theorem same_sign (hf : Continuous f) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (he : x ≤ y) :
    Real.sign (f x) = Real.sign (f y) := by
  have hm : Icc x y ⊆ Ioo a b := fun _ hz => ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  rcases (h.interior x hx).lt_or_gt with hn|hn <;>
    rcases (h.interior y hy).lt_or_gt with hp|hp
  · rw [sign_of_neg hn,sign_of_neg hp]
  · obtain ⟨z,hz,hf'⟩ := intermediate_value_Icc he hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f x) (f y) from ⟨hn.le,hp.le⟩)
    exact (h.interior z (hm hz) hf').elim
  · obtain ⟨z,hz,hf'⟩ := intermediate_value_Icc' he hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f y) (f x) from ⟨hp.le,hn.le⟩)
    exact (h.interior z (hm hz) hf').elim
  · rw [sign_of_pos hn,sign_of_pos hp]

theorem sign (hf : Continuous f) (hx : x ∈ Ioo a b) :
    arcSign f b = Real.sign (f x) := by
  rw [arcSign,h.previous]
  have hm : (a+b)/2 ∈ Ioo a b := by constructor <;> linarith [h.length]
  rcases le_total ((a+b)/2) x with he|he
  · exact h.same_sign hf hm hx he
  exact (h.same_sign hf hx hm he).symm

theorem above {z : ℝ} (hz : f z = 0) (hx : x ∈ Ioo a b) : x < z ↔ b ≤ z :=
  ⟨fun he => le_of_not_gt fun hn => h.interior z ⟨hx.1.trans he, hn⟩ hz, hx.2.trans_le⟩

theorem below {z : ℝ} (hz : f z = 0) (hx : x ∈ Ioo a b) : z < x ↔ z < b :=
  ⟨fun he => he.trans hx.2, fun he => lt_of_not_ge fun hn =>
    h.interior z ⟨hx.1.trans_le hn, he⟩ hz⟩

end SignArc
end DeGregorio

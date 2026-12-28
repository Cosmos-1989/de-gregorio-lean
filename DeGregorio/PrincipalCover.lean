module
public import DeGregorio.RayInterval
public import DeGregorio.ArcPartition
public import DeGregorio.Orientations
public import DeGregorio.FlowLevels

/-! # Tracking a fixed finite family of principal arcs on the lift -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Pieces
open Gaps


def AtRoot (f : ℝ → ℝ) (z U : ℝ) (n : ℕ) :=
  ∀ y ∈ Ioc (0:ℝ) (8*π), ∀ ε σ : ℝ, |ε| = 1 → |σ| = 1 →
    ∃ a b : Fin n → ℝ, Cover (fun t => σ*f (z+ε*t)) y U a b

def around (f : ℝ → ℝ) (E : Set ℝ) (z : ℝ) :=
  incident f (E ∩ Icc (z-8*π) (z+8*π))

def number (f : ℝ → ℝ) (E : Set ℝ) (z : ℝ) := Nat.card (around f E z)

variable {w u X : Field} {E : Set ℝ} {T z U : ℝ}

theorem eight (h : RegularFlow w u X T) (z : ℝ) : X T (z+8*π) = X T z+8*π := by
  rw [show z+8*π = z+2*π+2*π+2*π+2*π by ring,h.lift,h.lift,h.lift,h.lift]
  ring

theorem surrounds (h : RegularFlow w u X T) (hz : w 0 z = 0)
    (hb : ∀ x ∈ omitted (w 0) E, |w T (X T x)| ≤ U) (hu : 0 ≤ U)
    {y : ℝ} (hy : |y-X T z| < 8*π) (hn : U < |w T y|) :
    ∃ i : around (w 0) E z, y ∈ Ioo (X T i.val.1) (X T i.val.2) := by
  have ha := eight h (z-8*π)
  rw [sub_add_cancel] at ha
  have hx := eight h z
  obtain ⟨x,rfl⟩ := h.onto y
  have ht : x ∈ Ioo (z-8*π) (z+8*π) := by
    rw [abs_lt] at hy
    exact ⟨h.increasing.lt_iff_lt.mp (by linarith only [ha,hy.1]),
      h.increasing.lt_iff_lt.mp (by linarith only [hx,hy.2])⟩
  have hp : Function.Periodic (w 0) (8*π) := by
    convert h.profile_initial.2.nsmul 4 using 1
    rw [nsmul_eq_mul]
    norm_num
    ring
  have h₀ : w 0 x ≠ 0 := fun he =>
    (abs_pos.mp (hu.trans_lt hn)) ((h.zero_iff x).mpr he)
  obtain ⟨a,b,h₁,h₂,hi,hs⟩ := enclosing_arc h.profile_initial.1.continuous
    ((hp.sub_eq z).trans hz) ((hp z).trans hz) ht h₀
  have hg : (a,b) ∈ around (w 0) E z := by
    refine ⟨hi,?_⟩
    by_cases he : a ∈ E
    · exact .inl ⟨he,h₁,hi.length.le.trans h₂⟩
    by_cases he' : b ∈ E
    · exact .inr ⟨he',h₁.trans hi.length.le,h₂⟩
    exact (hn.not_ge (hb x ⟨a,b,hi,he,he',hs⟩)).elim
  exact ⟨⟨(a,b),hg⟩,h.increasing hs.1,h.increasing hs.2⟩

theorem principal_cover (h : RegularFlow w u X T) (hz : w 0 z = 0) (hs : Sparse E)
    (hb : ∀ x ∈ omitted (w 0) E, |w T (X T x)| ≤ U) (hu : 0 ≤ U) :
    AtRoot (w T) (X T z) U (number (w 0) E z) := by
  classical
  let I := around (w 0) E z
  have hi : I.Finite := (incidence_bound (w 0) (hs _ _)).1
  let _ := hi.fintype
  let p : Fin (number (w 0) E z) ≃ I := (Finite.equivFin I).symm
  intro y hy ε σ he hσ
  choose l r hm hk using fun i : I =>
    ray_interval (x:=X T z) h.profile_final.1.continuous
      (h.arc_iff.mpr i.property.1) hy.1 he hσ
  refine ⟨l ∘ p,r ∘ p,hy.1,hu,fun i => hm _,fun t ht => ?_⟩
  rw [abs_mul,hσ,one_mul]
  rcases le_or_gt |w T (X T z+ε*t)| U with hle|hlt
  · exact .inl hle
  have hv : |X T z+ε*t-X T z| < 8*π := by
    rw [add_sub_cancel_left,abs_mul,he,one_mul,abs_of_pos ht.1]
    exact ht.2.trans_le hy.2
  obtain ⟨i,hi'⟩ := surrounds h hz hb hu hv hlt
  refine .inr ⟨p.symm i,?_⟩
  simp only [Function.comp_apply,p.apply_symm_apply]
  exact hk i t ht hi'

end DeGregorio.Pieces

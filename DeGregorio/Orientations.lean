module
public import DeGregorio.EndpointSigns
public import DeGregorio.GapSum

/-!
# Retaining transitions between principal arcs

Assign the orientation to the right endpoint of the preceding arc.
Only nonzero orientations are retained. Neither a local sign change
at that point nor a choice among omitted arcs occurs in the definition.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio
open Gaps
open scoped Classical

def orientation (f : ℝ → ℝ) (E : Set ℝ) (z : ℝ) :=
  (arcSign f (successor (rightEnds f E) z) - arcSign f z) / 2

def retained (f : ℝ → ℝ) (E : Set ℝ) :=
  {z | z ∈ rightEnds f E ∧ orientation f E z ≠ 0}

theorem ends_sparse {f : ℝ → ℝ} {E : Set ℝ}
    (hf : Function.Periodic f (2*π)) (hs : Sparse E) : Sparse (rightEnds f E) := by
  intro a b
  have hc := (incidence_bound f (hs (a-2*π) b)).1.image Prod.snd
  refine hc.subset ?_
  rintro z ⟨⟨y,hy,he⟩,hz⟩
  change SignArc f y z at hy
  refine ⟨(y,z), ⟨hy, ?_⟩, rfl⟩
  rcases he with he|he
  · exact Or.inl ⟨he, by change a-2*π ≤ y; linarith [hy.size hf,hz.1],
      hy.length.le.trans hz.2⟩
  · exact Or.inr ⟨he, by change a-2*π ≤ z; linarith [hz.1,two_pi_pos], hz.2⟩

theorem Before.sparse {w u X : Field} {T : ℝ}
    (h : Before w u X T) (ht : Short w T) : Sparse (exceptional w X T) := by
  intro a b
  rw [inter_comm]
  exact finite_isolated ((isCompact_Icc).inter_right (exceptional_closed _ _ _))
    (fun _ hx => h.isolated ht hx.2)

theorem orientation_sum {f : ℝ → ℝ} {E : Set ℝ} (hf : SmoothDatum f) (hs : Sparse E)
    {a b c d x y : ℝ} (h₁ : (a,b) ∈ incident f E) (h₂ : (c,d) ∈ incident f E)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d) (hxy : x < y) :
    (∑' z : ℝ, if z ∈ retained f E ∩ Ioo x y then orientation f E z else 0) =
      (Real.sign (f y) - Real.sign (f x)) / 2 := by
  classical
  let R := rightEnds f E
  have hb : b ∈ R := ⟨a,h₁⟩
  have hd : d ∈ R := ⟨c,h₂⟩
  have h₃ := ends_sparse hf.2 hs
  have hbd : b ≤ d := (h₁.1.above h₂.1.right hx).mp (hxy.trans hy.2)
  have hu : (R ∩ Ico b d).Finite :=
    (h₃ b d).subset (fun _ hz => ⟨hz.1,Ico_subset_Icc_self hz.2⟩)
  let A := hu.toFinset
  have ha : ∀ z, z ∈ A ↔ z ∈ R ∩ Ico b d := fun _ => Finite.mem_toFinset _
  have eq (z : ℝ) (hz : z ∈ R) : z ∈ Ioo x y ↔ z ∈ Ico b d :=
    and_congr (h₁.1.above (endpoint_zero hz) hx) (h₂.1.below (endpoint_zero hz) hy)
  have he : ∀ z ∉ A, (if z ∈ retained f E ∩ Ioo x y then orientation f E z else 0) = 0 := by
    intro z hn
    apply ite_eq_right
    intro hv
    exact (hn ((ha z).mpr ⟨hv.1.1,(eq z hv.1.1).mp hv.2⟩)).elim
  rw [tsum_eq_sum he]
  calc
    _ = ∑ z ∈ A, orientation f E z := by
      refine Finset.sum_congr rfl (fun z hz => ?_)
      have hz' := (ha z).mp hz
      by_cases hn : orientation f E z = 0
      · simp [hn]
      · exact ite_eq_left ⟨⟨hz'.1, hn⟩,(eq z hz'.1).mpr hz'.2⟩
    _ = _ := by
      unfold orientation
      rw [← Finset.sum_div, h₃.telescope hb hd hbd _ A ha,
        h₁.1.sign hf.1.continuous hx, h₂.1.sign hf.1.continuous hy]

end DeGregorio

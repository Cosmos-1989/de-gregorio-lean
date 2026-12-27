module
public import DeGregorio.Orientations

/-!
# Alternation and separation

Use the sign of the preceding principal arc at every right endpoint.
Between consecutive retained endpoints, this sign changes just once.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
open Gaps

variable {f : ℝ → ℝ} {E : Set ℝ} {x y z : ℝ}

theorem arc_sign_cases (hf : SmoothDatum f) (hz : z ∈ rightEnds f E) :
    arcSign f z = -1 ∨ arcSign f z = 1 := by
  obtain ⟨a,ha,_⟩ := hz
  change SignArc f a z at ha
  have hm : (a+z)/2 ∈ Ioo a z := by constructor <;> linarith [ha.length]
  rw [ha.sign hf.1.continuous hm]
  exact Real.sign_apply_eq_of_ne_zero _ (ha.interior _ hm)

theorem orientation_eq (hf : SmoothDatum f) (hr : Sparse E)
    (hx : x ∈ retained f E) (hy : y ∈ rightEnds f E) (hxy : x < y) :
    orientation f E x = -arcSign f x ∧ arcSign f (successor (rightEnds f E) x) = -arcSign f x := by
  have hn := ((ends_sparse hf.2 hr).next hy hxy).1.1
  have he := hx.2
  unfold orientation at he ⊢
  rcases arc_sign_cases hf hx.1 with h|h <;> rcases arc_sign_cases hf hn with h'|h' <;>
    norm_num [h,h'] at he <;> norm_num [h,h']

theorem alternate (hf : SmoothDatum f) (hs : Sparse E) (hx : x ∈ retained f E)
    (hy : y ∈ retained f E) (hxy : x < y) (hz : z ∈ rightEnds f E) (hyz : y < z)
    (hgap : ∀ t ∈ Ioo x y, t ∉ retained f E) : orientation f E y = -orientation f E x := by
  let R := rightEnds f E
  have hr := ends_sparse hf.2 hs
  have he := hr.next hy.1 hxy
  have hn : x < successor R x := he.1.2
  have hm : successor R x ≤ y := he.2 ⟨hy.1,hxy⟩
  have h₀ : (R ∩ Ico (successor R x) y).Finite :=
    (hr _ _).subset (fun _ ht => ⟨ht.1,Ico_subset_Icc_self ht.2⟩)
  have hu := hr.telescope he.1.1 hy.1 hm (arcSign f) h₀.toFinset
    (fun _ => Finite.mem_toFinset _)
  rw [Finset.sum_eq_zero (fun t ht => by
    have ht' := (h₀.mem_toFinset).mp ht
    have hv : orientation f E t = 0 := by
      by_contra ne
      exact hgap t ⟨hn.trans_le ht'.2.1,ht'.2.2⟩ ⟨ht'.1,ne⟩
    exact (div_eq_zero_iff.mp hv).resolve_right (by norm_num))] at hu
  rw [(orientation_eq hf hs hy hz hyz).1,(orientation_eq hf hs hx hy.1 hxy).1]
  linarith only [hu,(orientation_eq hf hs hx hy.1 hxy).2]

theorem separated {a b c d : ℝ} (hf : SmoothDatum f) (hs : Sparse E)
    (h₁ : (a,b) ∈ incident f E) (h₂ : (c,d) ∈ incident f E)
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo c d)
    (hsign : Real.sign (f x) = Real.sign (f y)) (hz : z ∈ retained f E)
    (hm : z ∈ Ioo x y) : (E ∩ Ioo x y).Nonempty := by
  have h₃ : b ≤ z := (h₁.1.above (endpoint_zero hz.1) hx).mp hm.1
  have h₄ : z < d := hm.2.trans hy.2
  have hd : d ∈ rightEnds f E := ⟨c,h₂⟩
  suffices ∃ r ∈ rightEnds f E, b < r ∧ r < d by
    obtain ⟨r,⟨l,h,he⟩,hbr,hrd⟩ := this
    change SignArc f l r at h
    have hl := hx.2.trans_le (h₁.1.ordered h hbr)
    have hr := (h.ordered h₂.1 hrd).trans_lt hy.1
    rcases he with he|he
    · exact ⟨l,he,hl,h.length.trans hr⟩
    · exact ⟨r,he,hl.trans h.length,hr⟩
  rcases h₃.eq_or_lt with he|he
  · subst z
    have hn := (ends_sparse hf.2 hs).next hd h₄
    refine ⟨_,hn.1.1,hn.1.2, (hn.2 ⟨hd,h₄⟩).lt_of_ne ?_⟩
    intro hn'
    apply hz.2
    rw [orientation, hn', h₁.1.sign hf.1.continuous hx, h₂.1.sign hf.1.continuous hy,hsign]
    ring
  · exact ⟨z,hz.1,he,h₄⟩

end DeGregorio

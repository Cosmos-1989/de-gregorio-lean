module
public import DeGregorio.CenterMass
public import DeGregorio.EndpointSigns

/-! # Intersecting a sign interval with an oriented ray -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Pieces


variable {f : ℝ → ℝ} {y a b : ℝ}

theorem uniform_of_ne (hf : Continuous f) (h : ∀ s ∈ Ioo a b, f s ≠ 0) :
    uniform f a b := by
  unfold uniform
  by_contra! hh
  obtain ⟨⟨x,hx,hn⟩,z,hz,hp⟩ := hh
  rcases le_total x z with he|he
  · obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc he hf.continuousOn
      (show (0:ℝ) ∈ Icc (f x) (f z) from ⟨hn.le,hp.le⟩)
    exact h s ⟨hx.1.trans_le hs.1,hs.2.trans_lt hz.2⟩ hs'
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc' he hf.continuousOn
    (show (0:ℝ) ∈ Icc (f x) (f z) from ⟨hn.le,hp.le⟩)
  exact h s ⟨hz.1.trans_le hs.1,hs.2.trans_lt hx.2⟩ hs'

theorem trim (hy : 0 < y) (hf : Continuous f) (hab : a < b)
    (hn : ∀ r ∈ Ioo a b, f r ≠ 0) :
    ∃ l r, (0 ≤ l ∧ l ≤ r ∧ r ≤ y ∧ uniform f l r) ∧
      ∀ t ∈ Ioo 0 y, t ∈ Ioo a b → t ∈ Ioo l r := by
  let c := fun s => min y (max 0 s)
  have hm : Monotone c := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
  refine ⟨c a,c b,⟨le_min hy.le (le_max_left _ _),hm hab.le,min_le_left _ _,
    uniform_of_ne hf ?_⟩,?_⟩
  · intro s hs
    have hs₀ : 0 < s := lt_of_le_of_lt (le_min hy.le (le_max_left _ _)) hs.1
    have hsy := hs.2.trans_le (min_le_left _ _)
    exact hn s ⟨(le_max_right (0:ℝ) a).trans_lt ((min_lt_iff.mp hs.1).resolve_left hsy.not_gt),
      (lt_max_iff.mp (hs.2.trans_le (min_le_right _ _))).resolve_left hs₀.not_gt⟩
  intro t ht ht'
  exact ⟨lt_of_le_of_lt (min_le_right _ _) (max_lt ht.1 ht'.1),
    lt_min ht.2 (ht'.2.trans_le (le_max_right _ _))⟩

theorem ray_interval (hf : Continuous f) (h : SignArc f a b)
    {x ε σ : ℝ} (hy : 0 < y) (he : |ε| = 1) (hs : |σ| = 1) :
    ∃ l r, (0 ≤ l ∧ l ≤ r ∧ r ≤ y ∧ uniform (fun t => σ*f (x+ε*t)) l r) ∧
      ∀ t ∈ Ioo 0 y, x+ε*t ∈ Ioo a b → t ∈ Ioo l r := by
  have hn : σ ≠ 0 := abs_ne_zero.mp (by rw [hs]; norm_num)
  have hc : Continuous (fun t => σ*f (x+ε*t)) := by fun_prop
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · obtain ⟨l,r,hl,hr⟩ := trim hy hc (sub_lt_sub_right h.length x)
      (fun s h' => mul_ne_zero hn (h.interior _ ⟨by linarith [h'.1],by linarith [h'.2]⟩))
    exact ⟨l,r,hl,fun t ht h' => hr t ht ⟨by linarith [h'.1],by linarith [h'.2]⟩⟩
  obtain ⟨l,r,hl,hr⟩ := trim hy hc (sub_lt_sub_left h.length x)
    (fun s h' => mul_ne_zero hn (h.interior _ ⟨by linarith [h'.2],by linarith [h'.1]⟩))
  exact ⟨l,r,hl,fun t ht h' => hr t ht ⟨by linarith [h'.2],by linarith [h'.1]⟩⟩

end DeGregorio.Pieces

module
public import DeGregorio.Interval

/-! # Telescoping over consecutive members of a locally finite set of endpoints -/

@[expose] public section
noncomputable section
open Set
namespace DeGregorio.Gaps

def Sparse (R : Set ℝ) : Prop := ∀ a b, (R ∩ Icc a b).Finite

def successor (R : Set ℝ) (x : ℝ) := sInf (R ∩ Ioi x)

variable {R : Set ℝ} {x y : ℝ}

theorem Sparse.next (h : Sparse R) (hy : y ∈ R) (hxy : x < y) :
    IsLeast (R ∩ Ioi x) (successor R x) := by
  have hf : (R ∩ Ioc x y).Finite :=
    (h x y).subset (fun _ hs => ⟨hs.1, Ioc_subset_Icc_self hs.2⟩)
  obtain ⟨z,⟨hz,h₁,h₂⟩,hm⟩ := hf.isCompact.exists_isMinOn
    ⟨y,hy,hxy,le_rfl⟩ (continuous_id.continuousOn)
  have hl : IsLeast (R ∩ Ioi x) z := by
    refine ⟨⟨hz,h₁⟩, ?_⟩
    rintro t ⟨ht,hx⟩
    rcases le_total t y with hv|hv
    · exact isMinOn_iff.mp hm t ⟨ht,hx,hv⟩
    exact h₂.trans hv
  rw [successor, hl.csInf_eq]
  exact hl

theorem Sparse.previous (h : Sparse R) (hx : x ∈ R) (hy : y ∈ R) (hxy : x < y) :
    ∃ z ∈ R ∩ Ico x y, successor R z = y := by
  have hf : (R ∩ Ico x y).Finite :=
    (h x y).subset (fun _ hs => ⟨hs.1, Ico_subset_Icc_self hs.2⟩)
  obtain ⟨z,hz,hm⟩ := hf.isCompact.exists_isMaxOn
    ⟨x,hx,le_rfl,hxy⟩ (continuous_id.continuousOn)
  have hl := h.next hy hz.2.2
  have hn : z < successor R z := hl.1.2
  refine ⟨z,hz,le_antisymm (hl.2 ⟨hy,hz.2.2⟩) ?_⟩
  exact le_of_not_gt fun hg =>
    hn.not_ge (isMaxOn_iff.mp hm _ ⟨hl.1.1,hz.2.1.trans hn.le,hg⟩)

theorem Sparse.sum_next (h : Sparse R) (hx : x ∈ R) (hy : y ∈ R) (g : ℝ → ℝ)
    (A B : Finset ℝ) (ha : ∀ z, z ∈ A ↔ z ∈ R ∩ Ico x y)
    (hb : ∀ z, z ∈ B ↔ z ∈ R ∩ Ioc x y) :
    ∑ z ∈ A, g (successor R z) = ∑ z ∈ B, g z := by
  have hv (z : ℝ) (hz : z ∈ A) := h.next hy ((ha z).mp hz).2.2
  refine Finset.sum_bij (fun z _ => successor R z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    have he := (ha z).mp hz
    exact (hb _).mpr ⟨(hv z hz).1.1,he.2.1.trans_lt (hv z hz).1.2,
      (hv z hz).2 ⟨hy,he.2.2⟩⟩
  · intro a h₁ b h₂ he
    have ho (r s : ℝ) (hr : r ∈ A) (hs : s ∈ A) (heq : successor R r = successor R s)
        (hl : r < s) : False := by
      have hle : successor R r ≤ s := (hv r hr).2 ⟨((ha s).mp hs).1, hl⟩
      rw [heq] at hle
      exact (show s < successor R s from (hv s hs).1.2).not_ge hle
    exact le_antisymm (le_of_not_gt (ho b a h₂ h₁ he.symm)) (le_of_not_gt (ho a b h₁ h₂ he))
  · intro z hz
    have hd := (hb _).mp hz
    obtain ⟨a,ha',he⟩ := h.previous hx hd.1 hd.2.1
    exact ⟨a, (ha a).mpr ⟨ha'.1,ha'.2.1,ha'.2.2.trans_le hd.2.2⟩,he⟩

theorem Sparse.telescope (h : Sparse R) (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≤ y)
    (g : ℝ → ℝ) (A : Finset ℝ) (ha : ∀ z, z ∈ A ↔ z ∈ R ∩ Ico x y) :
    (∑ z ∈ A, (g (successor R z) - g z)) = g y - g x := by
  let S := (h x y).toFinset
  have hm : ∀ z, z ∈ S ↔ z ∈ R ∩ Icc x y := fun _ => Finite.mem_toFinset _
  have hs : S.erase y = A := by
    ext z
    rw [Finset.mem_erase,hm,ha]
    exact ⟨fun ⟨hn,hz⟩ => ⟨hz.1,hz.2.1,hz.2.2.lt_of_ne hn⟩,
      fun hz => ⟨hz.2.2.ne,hz.1,hz.2.1,hz.2.2.le⟩⟩
  have hb : ∀ z, z ∈ S.erase x ↔ z ∈ R ∩ Ioc x y := by
    intro z
    rw [Finset.mem_erase, hm]
    exact ⟨fun ⟨hn,hz⟩ => ⟨hz.1,hz.2.1.lt_of_ne hn.symm,hz.2.2⟩,
      fun hz => ⟨hz.2.1.ne',hz.1,hz.2.1.le,hz.2.2⟩⟩
  rw [Finset.sum_sub_distrib,h.sum_next hx hy g _ _ ha hb, ← hs]
  linarith only [Finset.sum_erase_add _ g ((hm x).mpr ⟨hx,le_rfl,hxy⟩),
    Finset.sum_erase_add _ g ((hm y).mpr ⟨hy,hxy,le_rfl⟩)]

end DeGregorio.Gaps

module
public import DeGregorio.ArcPartition

/-! # The two sign arcs at a simple root -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio.Fisher

variable {f : ℝ → ℝ} {x c : ℝ}

theorem simple_isolated (hf : SmoothDatum f) (he : f x = 0) (hd : deriv f x ≠ 0) :
    IsolatedZero f x :=
  ⟨he,isolated_of_jet hf 1 (by simpa only [iteratedDeriv_one] using hd)⟩

theorem following (hf : SmoothDatum f) (hx : IsolatedZero f x) :
    ∃ r, SignArc f x r := by
  obtain ⟨a,b,he,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {v | f v = 0 → v = x} ∈ 𝓝 x from hx.2)
  obtain ⟨y,hy,hb⟩ := exists_between he.2
  have hv : f y ≠ 0 := fun h => hy.ne (hn ⟨he.1.trans hy,hb⟩ h).symm
  obtain ⟨_,d,_,hd,_,h₂⟩ := roots_outside hf.2 hx.1 x y
  obtain ⟨l,r,hl,_,h,hh⟩ := enclosing_arc hf.1.continuous hx.1 hd ⟨hy,h₂⟩ hv
  have h₀ : l = x := hn ⟨he.1.trans_le hl,hh.1.trans hb⟩ h.left
  subst l
  exact ⟨r,h⟩

theorem preceding (hf : SmoothDatum f) (hx : IsolatedZero f x) :
    ∃ l, SignArc f l x := by
  obtain ⟨a,b,he,hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {v | f v = 0 → v = x} ∈ 𝓝 x from hx.2)
  obtain ⟨y,ha,hy⟩ := exists_between he.1
  have hv : f y ≠ 0 := fun h => hy.ne (hn ⟨ha,hy.trans he.2⟩ h)
  obtain ⟨d,_,hd,_,h₁,_⟩ := roots_outside hf.2 hx.1 y x
  obtain ⟨l,r,_,hr,h,hh⟩ := enclosing_arc hf.1.continuous hd hx.1 ⟨h₁,hy⟩ hv
  have h₀ : r = x := hn ⟨ha.trans hh.2,hr.trans_lt he.2⟩ h.right
  subst r
  exact ⟨l,h⟩

theorem left_range (hf : SmoothDatum f) {g : ℝ → ℝ} :
    Function.support (fun y => weight f (Ico c (c+2*π)) y * g y) ⊆
      Set.range (fun z : Arcs f c => z.val.1) := by
  intro y hy
  have he := left_ne_zero_of_mul (Function.mem_support.mp hy)
  unfold weight at he
  split at he
  · rename_i h
    obtain ⟨r,hr⟩ := following hf (simple_isolated hf h.2 (abs_ne_zero.mp he))
    exact ⟨⟨(y,r),hr,h.1⟩,rfl⟩
  exact (he rfl).elim

theorem right_range (hf : SmoothDatum f) (hc : f c = 0) {g : ℝ → ℝ} :
    Function.support (fun y => weight f (Ioc c (c+2*π)) y * g y) ⊆
      Set.range (fun z : Arcs f c => z.val.2) := by
  intro y hy
  have he := left_ne_zero_of_mul (Function.mem_support.mp hy)
  unfold weight at he
  split at he
  · rename_i h
    obtain ⟨l,hl⟩ := preceding hf (simple_isolated hf h.2 (abs_ne_zero.mp he))
    have hs : c ≤ l := le_of_not_gt fun hb => hl.interior c ⟨hb,h.1.1⟩ hc
    exact ⟨⟨(l,y),hl,hs,hl.length.trans_le h.1.2⟩,rfl⟩
  exact (he rfl).elim

end DeGregorio.Fisher

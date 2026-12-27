module
public import DeGregorio.Exceptional
public import DeGregorio.Isolation

/-!
# A compactness argument for the omitted arcs

Take the closure of the union of omitted arcs. It is enough to prove
that this closure misses each exceptional label. Only isolation of the
exceptional zeros is needed. All other zeros may accumulate.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio

structure SignArc (f : ℝ → ℝ) (a b : ℝ) : Prop where
  length : a < b
  left : f a = 0
  right : f b = 0
  interior : ∀ y ∈ Ioo a b, f y ≠ 0

def omitted (f : ℝ → ℝ) (E : Set ℝ) :=
  {x | ∃ a b, SignArc f a b ∧ a ∉ E ∧ b ∉ E ∧ x ∈ Ioo a b}

theorem isolates_omitted {f : ℝ → ℝ} {E : Set ℝ} {z : ℝ}
    (hz : z ∈ E) (hi : IsolatedZero f z) : z ∉ closure (omitted f E) := by
  obtain ⟨l,r,hm,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {x | f x = 0 → x = z} ∈ 𝓝 z from hi.2)
  intro h
  obtain ⟨x,hx,a,b,ha,he,hf,hx'⟩ :=
    (_root_.mem_closure_iff.mp h) (Ioo l r) isOpen_Ioo hm
  rcases le_or_gt z a with hza|haz
  · have heq : a = z := hb ⟨hm.1.trans_le hza, hx'.1.trans hx.2⟩ ha.left
    exact he (heq.symm ▸ hz)
  rcases le_or_gt b z with hbz|hzb
  · have heq : b = z := hb ⟨hx.1.trans hx'.2,hbz.trans_lt hm.2⟩ ha.right
    exact hf (heq.symm ▸ hz)
  exact ha.interior z ⟨haz,hzb⟩ hi.1

theorem compact_uniform {s : Set ℝ} (hs : IsCompact s) {F : Field} {T : ℝ}
    (h : ∀ x ∈ s, locallyBounded F T x) :
    ∃ M, ∀ y ∈ s, ∀ t ∈ Ico 0 T, |F t y| ≤ M := by
  refine hs.induction_on (p := fun U => ∃ M, ∀ y ∈ U, ∀ t ∈ Ico 0 T, |F t y| ≤ M)
    ⟨0, fun _ he => (notMem_empty _ he).elim⟩ ?_ ?_ ?_
  · rintro _ _ hst ⟨M,hM⟩
    exact ⟨M, fun y hy => hM y (hst hy)⟩
  · rintro _ _ ⟨M,hM⟩ ⟨N,hN⟩
    refine ⟨max M N, fun y hy t ht => ?_⟩
    rcases hy with hy|hy
    · exact (hM _ hy t ht).trans (le_max_left _ _)
    · exact (hN _ hy t ht).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨M,hM⟩ := h x hx
    exact ⟨{y | ∀ t ∈ Ico 0 T, |F t y| ≤ M}, mem_nhdsWithin_of_mem_nhds hM,
      M, fun _ hy => hy⟩

theorem omitted_shift {f : ℝ → ℝ} {E : Set ℝ} {p : ℝ}
    (hf : Function.Periodic f p) (he : ∀ x, x - p ∈ E ↔ x ∈ E)
    {x : ℝ} (hx : x ∈ omitted f E) : x - p ∈ omitted f E := by
  obtain ⟨a,b,ha,hl,hr,hx⟩ := hx
  refine ⟨a-p,b-p,⟨sub_lt_sub_right ha.length _, (hf.sub_eq _).trans ha.left,
    (hf.sub_eq _).trans ha.right, ?_⟩, mt (he a).mp hl, mt (he b).mp hr,
    sub_lt_sub_right hx.1 _, sub_lt_sub_right hx.2 _⟩
  intro y hy
  rw [← hf y]
  exact ha.interior _ ⟨by linarith [hy.1], by linarith [hy.2]⟩

theorem local_shift {F : Field} {p T x : ℝ}
    (hf : ∀ t ∈ Ico 0 T, Function.Periodic (F t) p)
    (hx : locallyBounded F T x) : locallyBounded F T (x-p) := by
  obtain ⟨M,hM⟩ := hx
  have hc : Tendsto (fun y => y+p) (𝓝 (x-p)) (𝓝 x) := by
    simpa using (show Continuous (fun y : ℝ => y+p) by fun_prop).tendsto (x-p)
  refine ⟨M, (hc.eventually hM).mono fun y hy t ht => ?_⟩
  simpa only [(hf t ht) y] using hy t ht

end DeGregorio

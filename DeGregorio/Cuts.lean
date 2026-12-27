module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Semicircle cuts and positive quadratic forms

Work with finitely many centers, with repetitions allowed. Between consecutive
folded coordinates the contribution to distance is a single two-part cut.
The exponential of that contribution preserves positivity by a two-term
decomposition. No assumption on Fourier convergence is needed.
-/

@[expose] public section
open Finset Real
namespace DeGregorio.Cuts

variable {ι : Type*} [Fintype ι]

/-- Positivity on arbitrary signed vectors. -/
def Positive (E : ι → ι → ℝ) : Prop :=
  ∀ a : ι → ℝ, 0 ≤ ∑ i, ∑ j, E i j * a i * a j

theorem ones : Positive (ι := ι) (fun _ _ => 1) := by
  intro a
  simp only [one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_self_nonneg _

private def sign (b : Bool) : ℝ := if b then 1 else -1

private theorem split_entry (b c : Bool) (w e x y : ℝ) :
    (e * (if b = c then 1 else w)) * x * y =
    (1 + w) / 2 * (e * x * y) + (1 - w) / 2 * (e * (sign b * x) * (sign c * y)) := by
  cases b <;> cases c <;> simp [sign] <;> ring

/-- Damping the entries between opposite sides of a cut preserves positivity. -/
theorem damp {E : ι → ι → ℝ} (hE : Positive E) (b : ι → Bool)
    {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    Positive (fun i j => E i j * (if b i = b j then 1 else w)) := by
  intro a
  have h₁ := mul_nonneg (show 0 ≤ (1 + w) / 2 by positivity) (hE a)
  have h₂ := mul_nonneg (show 0 ≤ (1 - w) / 2 by linarith)
    (hE (fun i => sign (b i) * a i))
  simp only [split_entry, sum_add_distrib, ← Finset.mul_sum]
  exact add_nonneg h₁ h₂

/-- The accumulated cut distance up to the position u on the folded interval.
Points in the second half have the complementary cut membership. -/
noncomputable def partialDist (t : ι → ℝ) (b : ι → Bool) (u : ℝ) (i j : ι) : ℝ :=
  if b i = b j then |min (t i) u - min (t j) u|
  else u - |min (t i) u - min (t j) u|

private noncomputable def color (t : ι → ℝ) (b : ι → Bool) (w : ℝ) (i : ι) : Bool :=
  if t i ≤ w then b i else !b i

omit [Fintype ι] in
private theorem cut_step (t : ι → ℝ) (b : ι → Bool) {w u : ℝ} (hw : w ≤ u)
    (h : ∀ i, t i ≤ w ∨ u ≤ t i) (i j : ι) :
    partialDist t b u i j = partialDist t b w i j +
      (if color t b w i = color t b w j then 0 else u - w) := by
  unfold partialDist color
  by_cases hi : t i ≤ w <;> by_cases hj : t j ≤ w
  · simp only [ite_eq_left hi, ite_eq_left hj, min_eq_left hi, min_eq_left hj,
      min_eq_left (hi.trans hw), min_eq_left (hj.trans hw)]
    split <;> ring
  · have hj' := (h j).resolve_left hj
    simp only [ite_eq_left hi, ite_eq_right hj, min_eq_left hi, min_eq_left (hi.trans hw),
      min_eq_right hj', min_eq_right (hw.trans hj'),
      abs_of_nonpos (sub_nonpos.mpr hi), abs_of_nonpos (sub_nonpos.mpr (hi.trans hw))]
    cases b i <;> cases b j <;> simp
  · have hi' := (h i).resolve_left hi
    simp only [ite_eq_right hi, ite_eq_left hj, min_eq_right hi', min_eq_right (hw.trans hi'),
      min_eq_left hj, min_eq_left (hj.trans hw),
      abs_of_nonneg (sub_nonneg.mpr hj), abs_of_nonneg (sub_nonneg.mpr (hj.trans hw))]
    cases b i <;> cases b j <;> simp
  · have hi' := (h i).resolve_left hi
    have hj' := (h j).resolve_left hj
    simp only [ite_eq_right hi, ite_eq_right hj, min_eq_right hi', min_eq_right (hw.trans hi'),
      min_eq_right hj', min_eq_right (hw.trans hj'), sub_self, abs_zero]
    cases b i <;> cases b j <;> simp

private theorem extend (t : ι → ℝ) (b : ι → Bool) {ξ w u : ℝ}
    (hξ : 0 ≤ ξ) (hw : w ≤ u) (h : ∀ i, t i ≤ w ∨ u ≤ t i)
    (hprev : Positive (fun i j => exp (-ξ * partialDist t b w i j))) :
    Positive (fun i j => exp (-ξ * partialDist t b u i j)) := by
  have hd := damp hprev (color t b w) (exp_pos (-ξ * (u - w))).le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hξ) (sub_nonneg.mpr hw)))
  have he : (fun i j => exp (-ξ * partialDist t b u i j)) =
      (fun i j => exp (-ξ * partialDist t b w i j) *
        (if color t b w i = color t b w j then 1 else exp (-ξ * (u - w)))) := by
    funext i j
    rw [cut_step t b hw h, mul_add, exp_add]
    split <;> simp
  rw [he]
  exact hd

/-- The folded exponential kernel is positive at every cutoff u. -/
theorem partial_positive (t : ι → ℝ) (b : ι → Bool) (ht : ∀ i, 0 ≤ t i)
    {ξ u : ℝ} (hξ : 0 ≤ ξ) (hu : 0 ≤ u) :
    Positive (fun i j => exp (-ξ * partialDist t b u i j)) := by
  classical
  have hz : Positive (fun i j => exp (-ξ * partialDist t b 0 i j)) := by
    simpa [partialDist, min_eq_right (ht _)] using (ones (ι := ι))
  suffices h : ∀ S : Finset ℝ, ∀ y : ℝ, 0 ≤ y →
      (∀ x ∈ S, 0 ≤ x ∧ x < y) → (∀ i, t i < y → t i ∈ S) →
      Positive (fun i j => exp (-ξ * partialDist t b y i j)) by
    refine h ((univ.image t).filter (· < u)) u hu ?_ ?_
    · intro x hx
      obtain ⟨hi, hxu⟩ := mem_filter.mp hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hi
      exact ⟨ht i, hxu⟩
    · exact fun i hi => mem_filter.mpr ⟨mem_image_of_mem t (mem_univ i), hi⟩
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro y hy _ h
    refine extend t b hξ hy (fun i => .inr (le_of_not_gt (fun hi => ?_))) hz
    exact notMem_empty _ (h i hi)
  | insert w S hlt ih =>
    intro y _ hS hall
    obtain ⟨hw, hwy⟩ := hS w (mem_insert_self _ _)
    refine extend t b hξ hwy.le ?_ (ih w hw ?_ ?_)
    · intro i
      by_cases hi : t i < y
      · rcases mem_insert.mp (hall i hi) with h | h
        · exact .inl h.le
        · exact .inl (hlt _ h).le
      · exact .inr (le_of_not_gt hi)
    · exact fun x hx => ⟨(hS _ (mem_insert_of_mem hx)).1, hlt x hx⟩
    · exact fun i hi => (mem_insert.mp (hall i (hi.trans hwy))).resolve_left hi.ne

end DeGregorio.Cuts

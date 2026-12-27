module
public import DeGregorio.ThreeZeros

/-!
# Summing square roots of slopes

For each finite selection of roots charge the square root of the
slope at a root to the interval between its two neighbors. In the
induction we reserve one interval for each of the first two gaps.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace DeGregorio.Fisher

def slopeCost (f : ℝ → ℝ) := √(supNorm (deriv (deriv (deriv f))) / 6) / 2

theorem slopeCost_nonneg (f : ℝ → ℝ) : 0 ≤ slopeCost f := by
  unfold slopeCost
  positivity

theorem triple {f : ℝ → ℝ} (hf : SmoothDatum f) {l x r : ℝ} (hx : x ∈ Ioo l r)
    (hl : f l = 0) (he : f x = 0) (hr : f r = 0) :
    √|deriv f x| ≤ slopeCost f * (r-l) := by
  obtain ⟨t,_,ht⟩ := divided_difference hf.1 hx hl he hr
  have hv := hf.derivative.derivative.derivative
  have hh := supNorm_bound hv.1.continuous hv.2 t
  have hp := (abs_nonneg _).trans hh
  have hs := sub_pos.mpr hx.1
  have hu := sub_pos.mpr hx.2
  rw [ht,abs_div,abs_mul,abs_mul,abs_of_pos hs,abs_of_neg (sub_neg.mpr hx.2),
    neg_sub,abs_of_pos (by norm_num : (0:ℝ)<6),slopeCost]
  rw [sqrt_le_iff,mul_pow,div_pow,sq_sqrt (by positivity)]
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (hx.1.trans hx.2).le),?_⟩
  have hq := mul_le_mul_of_nonneg_right hh (mul_nonneg hs.le hu.le)
  have hw := mul_le_mul_of_nonneg_left (sq_nonneg ((x-l)-(r-x))) hp
  linarith only [hq,hw]

theorem charge {f : ℝ → ℝ} (hf : SmoothDatum f) (S : Finset ℝ) {l a r : ℝ}
    (hl : f l = 0) (hr : f r = 0) (ha : a ∈ Icc l r)
    (hs : ∀ x ∈ S, f x = 0 ∧ x ∈ Ioo l r ∧ a ≤ x) :
    ∑ x ∈ S, √|deriv f x| ≤ slopeCost f * ((r-l)+(r-a)) := by
  induction S using Finset.induction_on_min generalizing l a with
  | empty =>
    rw [Finset.sum_empty]
    exact mul_nonneg (slopeCost_nonneg _) (add_nonneg
      (sub_nonneg.mpr (ha.1.trans ha.2)) (sub_nonneg.mpr ha.2))
  | insert x S hx ih =>
    obtain ⟨h₀,he,h₁⟩ := hs x (Finset.mem_insert_self _ _)
    have hn : x ∉ S := fun hv => (hx x hv).false
    have ex : ∃ c ∈ Ioc x r, f c = 0 ∧ ∀ y ∈ S, c ≤ y := by
      rcases S.eq_empty_or_nonempty with hS|hS
      · exact ⟨r,⟨he.2,le_rfl⟩,hr,by simp [hS]⟩
      have hm := S.min'_mem hS
      have ht := hs _ (Finset.mem_insert_of_mem hm)
      exact ⟨_,⟨hx _ hm,ht.2.1.2.le⟩,ht.1,fun y hy => S.min'_le _ hy⟩
    obtain ⟨c,hc,hz,hm⟩ := ex
    have hi := ih h₀ ⟨hc.1.le,hc.2⟩ (fun y hy => by
      have ht := hs y (Finset.mem_insert_of_mem hy)
      exact ⟨ht.1,⟨hx y hy,ht.2.1.2⟩,hm y hy⟩)
    have hh := triple hf ⟨he.1,hc.1⟩ hl h₀ hz
    rw [Finset.sum_insert hn]
    linarith only [hh,hi,mul_le_mul_of_nonneg_left h₁ (slopeCost_nonneg f)]

end DeGregorio.Fisher

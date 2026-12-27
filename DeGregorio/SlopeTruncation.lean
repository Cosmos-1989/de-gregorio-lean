module
public import DeGregorio.ZeroSlopes

/-!
# Removing small slopes from a weighted crossing sum

The sum runs over the real line and vanishes off one half-open period.
A linear bound on the tail of the squared slopes is uniform in the
number and distribution of zeros.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio.Flux

def coefficient (f g : ℝ → ℝ) (a : ℝ) := g a * slope f a ^ 2
def largeSet (f : ℝ → ℝ) (B r : ℝ) (s : Finset ℝ) :=
  ∀ x, x ∈ s ↔ B * r < slope f x

theorem slope_positive {f : ℝ → ℝ} {a : ℝ} (ha : 0 < slope f a) :
    a ∈ Ico 0 (2*π) ∧ f a = 0 ∧ deriv f a = -slope f a := by
  unfold slope at *
  split at ha
  · rename_i he
    have hv : 0 < -deriv f a := (lt_max_iff.mp ha).resolve_right (lt_irrefl _)
    rw [ite_eq_left he, max_eq_left hv.le, neg_neg]
    exact ⟨he.1,he.2,rfl⟩
  exact ha.false.elim

namespace Profile
variable {f g : ℝ → ℝ} {B P : ℝ} (h : Profile f B)
include h

theorem slope_le (a : ℝ) : slope f a ≤ B * (2*π) :=
  (h.slopes.1.le_tsum a (fun z _ => (slope_bounds f z).1)).trans h.slopes.2

theorem large {r : ℝ} (hr : 0 < r) : ∃ s, largeSet f B r s := by
  have hn := h.slopes.1.tendsto_cofinite_zero.eventually_le_const (mul_pos h.pos hr)
  have hf : {x | B * r < slope f x}.Finite := by
    simpa only [not_le] using eventually_cofinite.mp hn
  exact ⟨hf.toFinset,fun x => hf.mem_toFinset⟩

theorem coefficients (hg : Test g P) : Summable (coefficient f g) := by
  refine .of_norm_bounded (h.slopes.1.mul_left (P*(B*(2*π)))) (fun x => ?_)
  simp only [coefficient, norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (slope_bounds f x).1]
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hg.bound x) (h.slope_le x) (slope_bounds f x).1 hg.nonneg) (slope_bounds f x).1

theorem truncated (hg : Test g P) {r : ℝ} (hr : 0 < r)
    {s : Finset ℝ} (hs : largeSet f B r s) :
    |(∑' x, coefficient f g x) - ∑ x ∈ s, coefficient f g x| ≤ P * (B*r) * (B*(2*π)) := by
  let F := fun x => if x ∈ s then coefficient f g x else 0
  have hz : ∀ x ∉ s, F x = 0 := fun x hx => ite_eq_right hx
  have hf : Summable F := summable_of_ne_finset_zero hz
  have he : (∑' x, F x) = ∑ x ∈ s, coefficient f g x := by
    rw [tsum_eq_sum hz]
    exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
  rw [← he, ← (h.coefficients hg).tsum_sub hf]
  have hp := hg.nonneg
  have hb := h.pos
  have hm (x : ℝ) : |coefficient f g x - F x| ≤ P * (B*r) * slope f x := by
    have hx := (slope_bounds f x).1
    by_cases hn : x ∈ s
    · simp only [F, hn, ite_true, sub_self, abs_zero]
      positivity
    · rw [show F x = 0 from hz x hn, sub_zero, coefficient, abs_mul, abs_pow,
        abs_of_nonneg hx, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hg.bound x) (le_of_not_gt (mt (hs x).mpr hn)) hx hp) hx
  have ht := (h.coefficients hg).sub hf
  have hh := (ht.abs.tsum_le_tsum hm (h.slopes.1.mul_left (P*(B*r))))
  rw [tsum_mul_left] at hh
  have ht' := norm_tsum_le_tsum_norm ht.norm
  simp only [norm_eq_abs] at ht'
  exact ht'.trans (hh.trans
    (mul_le_mul_of_nonneg_left h.slopes.2 (by positivity)))

end Profile
end DeGregorio.Flux

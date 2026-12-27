module
public import DeGregorio.FourierBasics
public import DeGregorio.Strip
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Summing slopes over the zeros of a periodic function

For a finite selection, charge the slope at a root to the preceding
label interval by Rolle's theorem. Put one periodic copy of the last
selected root before the first. The total charge fits in one period,
regardless of the topology of the zero set.
-/

@[expose] public section
noncomputable section
open Set Real Filter Topology
open scoped Classical
namespace DeGregorio.Flux

def Lip (f : ℝ → ℝ) (B : ℝ) := ∀ x y, |f x - f y| ≤ B * |x-y|

structure Profile (f : ℝ → ℝ) (B : ℝ) : Prop where
  diff : Differentiable ℝ f
  periodic : Function.Periodic f (2*π)
  pos : 0 < B
  lip : Lip (deriv f) B

structure Test (g : ℝ → ℝ) (P : ℝ) : Prop where
  cont : Continuous g
  periodic : Function.Periodic g (2*π)
  nonneg : 0 ≤ P
  bound : ∀ x, |g x| ≤ P
  lip : Lip g P

def rootWeight (f : ℝ → ℝ) (x : ℝ) :=
  if x ∈ Ico 0 (2*π) ∧ f x = 0 then |deriv f x| else 0

def slope (f : ℝ → ℝ) (x : ℝ) :=
  if x ∈ Ico 0 (2*π) ∧ f x = 0 then max (-deriv f x) 0 else 0

theorem lip_of_deriv {f : ℝ → ℝ} {B : ℝ} (hf : Differentiable ℝ f)
    (hh : ∀ y, |deriv f y| ≤ B) : Lip f B := by
  intro x y
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun z _ => hf z) (fun z _ => (norm_eq_abs _).le.trans (hh z))
    (mem_univ y) (mem_univ x)
  simpa only [norm_eq_abs] using he

theorem profile_of_smooth {f : ℝ → ℝ} (hf : SmoothDatum f) :
    ∃ B, Profile f B := by
  have hd := hf.derivative
  have hb := hd.derivative
  refine ⟨max 1 (supNorm (deriv (deriv f))),
    (contDiff_infty_iff_deriv.mp hf.1).1, hf.2, lt_max_of_lt_left zero_lt_one, ?_⟩
  exact lip_of_deriv (contDiff_infty_iff_deriv.mp hd.1).1 (fun x =>
    (supNorm_bound hb.1.continuous hb.2 x).trans (le_max_right _ _))

theorem slope_bounds (f : ℝ → ℝ) (x : ℝ) :
    0 ≤ slope f x ∧ slope f x ≤ rootWeight f x := by
  unfold slope rootWeight
  split
  · exact ⟨le_max_right _ _, max_le (neg_le_abs _) (abs_nonneg _)⟩
  · exact ⟨le_rfl,le_rfl⟩

namespace Profile
variable {f : ℝ → ℝ} {B : ℝ} (h : Profile f B)
include h

theorem gap {x y : ℝ} (hx : f x = 0) (hy : f y = 0) (he : x < y) :
    |deriv f y| ≤ B * (y-x) ∧ |deriv f x| ≤ B * (y-x) := by
  obtain ⟨z,hz,hzero⟩ := exists_deriv_eq_zero he h.diff.continuous.continuousOn (hx.trans hy.symm)
  have h₁ := h.lip y z
  have h₂ := h.lip x z
  rw [hzero, sub_zero, abs_of_pos (sub_pos.mpr hz.2)] at h₁
  rw [hzero, sub_zero, abs_of_neg (sub_neg.mpr hz.1),neg_sub] at h₂
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_left (by linarith [hz.1]) h.pos.le),
    h₂.trans (mul_le_mul_of_nonneg_left (by linarith [hz.2]) h.pos.le)⟩

theorem charge (s : Finset ℝ) {x b : ℝ} (hx : f x = 0) (hxb : x ≤ b)
    (hs : ∀ y ∈ s, f y = 0 ∧ x < y ∧ y ≤ b) :
    ∑ y ∈ s, |deriv f y| ≤ B * (b-x) := by
  induction s using Finset.induction_on_min generalizing x with
  | empty => exact (Finset.sum_empty).le.trans (mul_nonneg h.pos.le (sub_nonneg.mpr hxb))
  | insert a s ha ih =>
    have hn : a ∉ s := fun he => (ha a he).false
    obtain ⟨hz,hl,hr⟩ := hs a (Finset.mem_insert_self _ _)
    have hh := ih hz hr (fun y hy => by
      have he := hs y (Finset.mem_insert_of_mem hy)
      exact ⟨he.1,ha y hy,he.2.2⟩)
    rw [Finset.sum_insert hn]
    linarith only [hh, (h.gap hx hz hl).1]

theorem period_sum (s : Finset ℝ) : ∑ y ∈ s, rootWeight f y ≤ B * (2*π) := by
  classical
  let A := fun y => y ∈ Ico 0 (2*π) ∧ f y = 0
  let P := s.filter A
  have hp (y : ℝ) (hy : y ∈ P) : y ∈ Ico 0 (2*π) ∧ f y = 0 :=
    (Finset.mem_filter.mp hy).2
  unfold rootWeight
  rw [← Finset.sum_filter]
  change ∑ y ∈ P, |deriv f y| ≤ _
  rcases P.eq_empty_or_nonempty with he|he
  · rw [he,Finset.sum_empty]
    exact mul_nonneg h.pos.le two_pi_pos.le
  let b := P.max' he
  have hb := hp b (P.max'_mem he)
  have hl : b - 2*π < 0 := sub_neg.mpr hb.1.2
  have hh := h.charge P ((h.periodic.sub_eq b).trans hb.2)
    (show b - 2*π ≤ b from sub_le_self _ two_pi_pos.le)
    (fun y hy => ⟨(hp y hy).2,hl.trans_le (hp y hy).1.1,P.le_max' y hy⟩)
  rwa [sub_sub_cancel] at hh

theorem roots : Summable (rootWeight f) ∧ ∑' x, rootWeight f x ≤ B * (2*π) := by
  have hh := summable_of_sum_le (f := rootWeight f)
    (fun x => (slope_bounds f x).1.trans (slope_bounds f x).2) h.period_sum
  exact ⟨hh, hh.tsum_le_of_sum_le h.period_sum⟩

theorem slopes : Summable (slope f) ∧ ∑' x, slope f x ≤ B * (2*π) := by
  have hs := h.roots
  have hh := Summable.of_nonneg_of_le (fun x => (slope_bounds f x).1)
    (fun x => (slope_bounds f x).2) hs.1
  exact ⟨hh,(hh.tsum_le_tsum (fun x => (slope_bounds f x).2) hs.1).trans hs.2⟩

end Profile
end DeGregorio.Flux

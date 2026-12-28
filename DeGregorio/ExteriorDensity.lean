module
public import DeGregorio.WorkLower

/-! # The exterior density cut at a periodic zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Material Fisher


theorem product_dir {ε η : ℝ} (he : direction ε) (ha : direction η) : direction (ε*η) := by
  rcases ha with rfl|rfl
  · rwa [mul_one]
  rw [mul_neg_one]
  exact reverse_dir he

namespace Division

variable {ι : Type*} (d : Division ι) {g : ℝ → ℝ} {ε r s : ℝ} {i j k : ι}

def nearSource (g : ℝ → ℝ) (ε : ℝ) (i : ι) (η s : ℝ) :=
  d.outside g ε i η (min s (8*π))

variable {η : ℝ}

theorem outside_nn (g : ℝ → ℝ) (ε : ℝ) (i : ι) (η s : ℝ) : 0 ≤ d.outside g ε i η s :=
  le_max_right _ _

theorem outside_bound (he : direction ε) (ha : direction η)
    (f : ℝ → ℝ) (E : Set ℝ) (i : ι) (s : ℝ) :
    d.outside (core f E) ε i η s ≤ |oriented (ε*η) f (d.mid i) s| := by
  by_cases hu : η*s ∈ Ioo 0 (d.length ε i)
  · rw [d.outside_zero hu]
    exact abs_nonneg _
  rw [outside,d.ray_outside hu,sub_zero]
  refine (max_le (le_abs_self _) (abs_nonneg _)).trans ?_
  rw [oriented_abs he,oriented_abs (product_dir he ha),mul_assoc]
  exact core_le ..

end Division

namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε η : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem outside_end (he : direction ε) (ha : direction η) (i : ι) :
    d.outside g ε i η (8*π) = 0 := by
  have hp : Function.Periodic f (8*π) := by
    convert h.smooth.2.nsmul 4 using 1
    rw [nsmul_eq_mul]
    norm_num
    ring
  have hz := (h.assigned.roots i).2.1
  have hv : f (d.mid i + ε*η*(8*π)) = 0 := by
    rcases product_dir he ha with hx|hx
    · rw [hx,one_mul,hp,hz]
    rw [hx,neg_one_mul,← sub_eq_add_neg,hp.sub_eq,hz]
  refine le_antisymm ((d.outside_bound he ha f E i (8*π)).trans_eq ?_) (d.outside_nn ..)
  rw [oriented_abs (product_dir he ha),hv,abs_zero]

theorem near_compact (he : direction ε) (ha : direction η) (i : ι) :
    Scale.Compact (d.nearSource g ε i η) R (4*C*L R*√V) (8*π) := by
  obtain ⟨_,ht⟩ := h.core_test
  have hh := (turned_test he ht (d.mid i)).cont
  have hc := (h.masked he i).cont
  have hz (r : ℝ) (hr : 8*π < r) : d.nearSource g ε i η r = 0 := by
    rw [Division.nearSource,min_eq_right hr.le,h.outside_end he ha i]
  refine h.compact i (product_dir he ha) ?_ (fun _ _ => d.outside_nn ..) hz ?_
  · unfold Division.nearSource Division.outside
    fun_prop
  intro r
  rcases le_or_gt r (8*π) with hu|hu
  · rw [Division.nearSource,min_eq_left hu,abs_of_nonneg (d.outside_nn ..)]
    exact d.outside_bound he ha f E i r
  rw [hz r hu,abs_zero]
  exact abs_nonneg _

end Slice
end DeGregorio.Local

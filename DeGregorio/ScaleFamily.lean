module
public import DeGregorio.ScaleSplit
public import DeGregorio.TotalCharge
public import DeGregorio.BoundedRays

/-!
# All pairs at arbitrary shifts and scales

The single geometric input on same-sign pairs is an inverse
cube bound. The constant counts exactly the ordered pairs of
distinct indices. It vanishes for at most one center.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Finset
namespace DeGregorio.Scale
open Mixed

def pairBudget (R B A τ a T : ℝ) := 4/τ^2*A + 2*remainder R B τ a T

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem count_pairs (C : ℝ) :
    (∑ i : ι, ∑ j : ι, if i=j then 0 else C) =
      (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)-1)*C := by
  have he (i j : ι) : (if i=j then 0 else C) = C - (if i=j then C else 0) := by
    split <;> simp
  simp only [he,sum_sub_distrib,sum_ite_eq,Finset.mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul]
  ring

structure Family (x : ι → ℝ) (f : ι → ℝ → ℝ) (R B A T : ℝ) : Prop where
  density : ∀ i, Density (f i) R B
  admissible : ∀ i, Ray.Admissible (3/2) (f i)
  compact : ∀ i r, T < r → f i r = 0
  separated : ∀ i j, i ≠ j →
    physical (f i) (f j) (cubic (circleDist π (x i) (x j))) ≤ A

variable {x : ι → ℝ} {f g : ι → ℝ → ℝ} {R B A τ a T : ℝ}

theorem Family.total (hf : Family x f R B A T) (hx : ∀ i, x i ∈ Icc 0 (2*π))
    (ht : 0 < τ) (hu : τ ≤ 1) (ha : 0 < a) (haT : a ≤ T) :
    offSum x f ≤ (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)-1)*pairBudget R B A τ a T := by
  rw [← count_pairs (ι := ι)]
  refine sum_le_sum (fun i _ => sum_le_sum fun j _ => ?_)
  split
  · exact le_rfl
  rename_i hn
  have he := split_bound (hf.density i) (hf.density j) (hf.admissible i) (hf.admissible j)
    ht hu (dist_nonneg (hx i) (hx j)) ha haT (hf.compact i) (hf.compact j)
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_left (hf.separated i j hn) (by positivity)) le_rfl)

theorem all_centers (hf : Family x f R B A T) (hg : Family x g R B A T)
    (hx : ∀ i, x i ∈ Icc 0 (2*π)) (ht : 0 < τ) (hu : τ ≤ 1) (ha : 0 < a) (haT : a ≤ T) :
    rectangular x f g ≤ 151/(100*π) * (localD f + localD g)
      + 44*(Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)-1)*pairBudget R B A τ a T := by
  have hb := physical_comparison x f g hx hf.admissible hg.admissible
    (fun i => (hf.density i).pos) (fun i => (hg.density i).pos)
  linear_combination hb + 22*hf.total hx ht hu ha haT + 22*hg.total hx ht hu ha haT

end DeGregorio.Scale

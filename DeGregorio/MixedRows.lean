module
public import DeGregorio.StaticReduction
public import DeGregorio.MixedExpansion

/-! # Collecting the two orders of the shifted interaction by observation ray -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Mixed Moment


namespace Division

variable {ι : Type*} (d : Division ι) (g : ℝ → ℝ) {ε : ℝ}

def gap (ε : ℝ) (i j : ι) :=
  if ε = 1 then directed (d.center j) (d.center i) else directed (d.center i) (d.center j)

theorem gap_nn (ε : ℝ) (i j : ι) : 0 ≤ d.gap ε i j := by
  unfold gap
  split <;> exact directed_nonneg (d.center_mem _) (d.center_mem _)

def entry (ε : ℝ) (i j : ι) (L : ℝ → ℝ → ℝ → ℝ) :=
  if d.gap ε i j < 1 then
    physical (d.ray g ε i) (d.ray g (-ε) j) (L (d.gap ε i j)) else 0

variable [Fintype ι]

def ordered := ∑ i, ∑ j, d.entry g (-1) i j cubic
def row (ε : ℝ) (i : ι) := ∑ j, d.entry g ε i j offset
def reward (ε : ℝ) (i : ι) :=
  (Ray.D (Ray.profile (3/2) (d.ray g ε i))).toReal + 2*d.row g ε i
def both := ∑ i, (d.reward g (-1) i + d.reward g 1 i)

variable (ha : ∀ ε, direction ε → ∀ i, Ray.Admissible (3/2) (d.ray g ε i))
include ha

omit [Fintype ι] in
theorem entry_eq (i j : ι) :
    (if directed (d.center i) (d.center j) < 1 then
      physical (d.ray g (-1) i) (d.ray g 1 j)
        (mixed (99/100) (directed (d.center i) (d.center j))) else 0) =
    8*d.entry g (-1) i j cubic -
      2*(99/100)*(d.entry g (-1) i j offset + d.entry g 1 j i offset) := by
  simp only [entry,gap,ite_true,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1),neg_neg]
  split
  · rw [expansion (directed_nonneg (d.center_mem i) (d.center_mem j))
      (ha _ left i) (ha _ right j)]
    rw [show physical (d.ray g (-1) i) (d.ray g 1 j)
        (dual (directed (d.center i) (d.center j))) =
        physical (d.ray g 1 j) (d.ray g (-1) i) (offset (directed (d.center i) (d.center j)))
      from physical_flip _ _ _]
  ring

theorem excess_eq :
    d.mixedExcess g = 8*d.ordered g - 99/100*d.both g := by
  have hm : rectangular d.center (d.ray g (-1)) (d.ray g 1) =
      8*d.ordered g - 2*(99/100)*((∑ i, d.row g (-1) i) + ∑ j, d.row g 1 j) := by
    unfold rectangular
    simp only [d.entry_eq g ha,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_add_distrib,ordered,row]
    rw [Finset.sum_comm (f:=fun i j => d.entry g 1 j i offset)]
  rw [mixedExcess,hm]
  simp only [both,reward,Finset.sum_add_distrib,← Finset.mul_sum,localD]
  ring

end Division
end DeGregorio.Local

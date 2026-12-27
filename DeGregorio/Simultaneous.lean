module
public import DeGregorio.SpectralEstimate
public import DeGregorio.OffDiagonal
public import DeGregorio.MixedTransfer

/-!
# Simultaneous comparison of shifted physical integrals

Each selected entry of the rectangular sum is estimated before
adding the missing entries in the Laplace representation. The
right side consists of two square sums over all pairs.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Finset
namespace DeGregorio.Mixed

variable {ι : Type*} [Fintype ι] (x : ι → ℝ) (f g : ι → ℝ → ℝ)

def rectangular :=
  ∑ i, ∑ j, if directed (x i) (x j) < 1 then
    physical (f i) (g j) (mixed (99/100) (directed (x i) (x j))) else 0

def shortForm (k : ℝ) := ∑ i, ∑ j, if directed (x i) (x j) < 1 then
  rayForm (grad (f i)) (grad (g j)) k (directed (x i) (x j)) else 0

def squareCost (k : ℝ) :=
  ∑ i, ∑ j, fee (grad (f i)) (grad (f j)) k (circleDist π (x i) (x j))

def totalBill := ∑ i, ∑ j, bill (grad (f i)) (grad (f j)) (circleDist π (x i) (x j))

theorem bill_decomposition :
    totalBill x f = 8 * squareCost x f 3 + (9-4*(99/100))*squareCost x f 1 := by
  simp only [totalBill,bill,squareCost,sum_add_distrib,mul_sum]

variable (hx : ∀ i, x i ∈ Icc 0 (2*π)) (hf : ∀ i, Ray.Admissible (3/2) (f i))
  (hg : ∀ i, Ray.Admissible (3/2) (g i)) (nf : ∀ i r, 0 < r → 0 ≤ f i r)
  (ng : ∀ i r, 0 < r → 0 ≤ g i r)

include hx hf hg in
theorem short_comparison {k : ℝ} (hk : 0 < k) :
    shortForm x f g k ≤ (squareCost x f k + squareCost x g k) / 2 :=
  profile_comparison hk x hx (fun i => grad (f i)) (fun i => grad (g i))
    (fun i => (hf i).derivative.cont.measurable) (fun i => (hg i).derivative.cont.measurable)
    (fun i => (hf i).derivative.integrable) (fun i => (hg i).derivative.integrable)

include hx hf hg nf ng

theorem short_transfer :
    rectangular x f g ≤ 8 * shortForm x f g 3 + (9-4*(99/100))*shortForm x f g 1 := by
  simp only [rectangular,shortForm,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  · have hd := directed_nonneg (hx i) (hx j)
    have he := separated_transfer hd (hf i) (hg j) (nf i) (ng j)
    rw [pair_formula (hf i).derivative.integrable (hg j).derivative.integrable _ hd] at he
    exact he
  · simp

theorem joint_comparison : rectangular x f g ≤ (totalBill x f + totalBill x g)/2 := by
  rw [bill_decomposition,bill_decomposition]
  have h := short_transfer x f g hx hf hg nf ng
  have a := short_comparison x f g hx hf hg (by norm_num : (0:ℝ)<3)
  have b := short_comparison x f g hx hf hg (by norm_num : (0:ℝ)<1)
  linarith only [h,a,b]

end DeGregorio.Mixed

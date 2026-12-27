module
public import DeGregorio.Simultaneous

/-!
# Charging each diagonal only once
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Finset
namespace DeGregorio.Mixed

theorem bill_diagonal {F X : ℝ → ℝ} (hf : Ray.Signal F X) :
    bill X X 0 / 2 ≤ 151/(100*π) * (Ray.D F).toReal := by
  have h := hf.derivative.integrable
  have hm := hf.derivative.cont.measurable
  have he := Spectral.half_diagonal hf
  rw [pair_formula h h _ le_rfl] at he
  rw [bill,fee,fee,diagonal_exact hm h (by norm_num : (0:ℝ)<3),
    diagonal_exact hm h (by norm_num : (0:ℝ)<1)]
  exact he

theorem circle_refl (x : ℝ) : circleDist π x x = 0 := by
  simp [circleDist, min_eq_left (show (0:ℝ) ≤ 2*π by positivity)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (f g : ι → ℝ → ℝ)

def localD := ∑ i, (Ray.D (Ray.profile (3/2) (f i))).toReal

def offSum := ∑ i, ∑ j, if i = j then 0 else off (f i) (f j) (circleDist π (x i) (x j))

variable (hx : ∀ i, x i ∈ Icc 0 (2*π)) (hf : ∀ i, Ray.Admissible (3/2) (f i))
  (hg : ∀ i, Ray.Admissible (3/2) (g i)) (nf : ∀ i r, 0 < r → 0 ≤ f i r)
  (ng : ∀ i r, 0 < r → 0 ≤ g i r)

include hx hf nf

omit [Fintype ι] in
theorem bill_bound (i j : ι) :
    bill (grad (f i)) (grad (f j)) (circleDist π (x i) (x j)) / 2 ≤
      (if i = j then 151/(100*π) * (Ray.D (Ray.profile (3/2) (f i))).toReal else 0)
      + 22 * (if i = j then 0 else off (f i) (f j) (circleDist π (x i) (x j))) := by
  by_cases he : i = j
  · subst j
    simp only [ite_true,mul_zero,add_zero,circle_refl]
    exact bill_diagonal (hf i).signal
  rw [ite_eq_right he,ite_eq_right he,zero_add]
  linear_combination (off_diagonal (dist_nonneg (hx i) (hx j)) (hf i) (hf j) (nf i) (nf j))/2

theorem total_charge : totalBill x f / 2 ≤ 151/(100*π) * localD f + 22 * offSum x f := by
  have he := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => bill_bound x f hx hf nf i j
  simp only [sum_add_distrib,sum_ite_eq,Finset.mem_univ,ite_true,← sum_div] at he
  simpa only [totalBill,localD,offSum,mul_sum] using he

include hg ng in
theorem physical_comparison :
    rectangular x f g ≤ 151/(100*π) * (localD f + localD g) + 22 * (offSum x f + offSum x g) := by
  have ha := joint_comparison x f g hx hf hg nf ng
  have hb := total_charge x f hx hf nf
  have hc := total_charge x g hx hg ng
  linear_combination ha + hb + hc

end DeGregorio.Mixed

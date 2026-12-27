module
public import DeGregorio.GradientBarrier

/-!
# Comparing the slope and its correction

Estimate both components by differentiating the squared error times
1-t. The short time bound then gives a uniform factor of two.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flat
open Flow

def discrepancy (w X : Field) : Field := fun t x =>
  (dx w t (X t x) - dx w 0 x) ^ 2 + theta w X t x ^ 2

theorem error_product {W v t : ℝ} (hw : W ^ 2 ≤ v) (ht : t ∈ Icc (0 : ℝ) 1)
    (d z a b : ℝ) :
    (-1) * (d ^ 2 + z ^ 2) + (1 - t) * (2 * d * (W * a) + 2 * z * (W * b)) -
      v * (a ^ 2 + b ^ 2) ≤ 0 := by
  have h₁ : 2 * d * (W * a) + 2 * z * (W * b) ≤
      d ^ 2 + z ^ 2 + v * (a ^ 2 + b ^ 2) := by
    linarith only [sq_nonneg (d - W * a), sq_nonneg (z - W * b),
      mul_le_mul_of_nonneg_right hw (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hv := (sq_nonneg W).trans hw
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht.2)
  have h₃ := mul_nonneg ht.1 (show 0 ≤ d ^ 2 + z ^ 2 + v * (a ^ 2 + b ^ 2) by positivity)
  linarith only [h₂,h₃]

namespace Window
variable {w u X : Field} {a b T x : ℝ} (h : Window w u X a b T)
include h

theorem brief : T ≤ 1 / 100 := h.short.trans (horizon_bounds _).2.1

theorem square_w (hx : x ∈ Icc a b) : w T (X T x) ^ 2 ≤ |w 0 x| * dx X T x := by
  have hs := h.small T (right_mem_Icc.mpr h.time) x hx
  have h₁ := mul_le_mul_of_nonneg_right hs (abs_nonneg (w T (X T x)))
  rw [← sq, sq_abs, one_mul] at h₁
  exact h₁.trans_eq (by rw [h.advect, abs_mul, abs_of_pos (h.jac_pos x)])

theorem error_rate (hx : x ∈ Icc a b) :
    ∃ d, HasDerivAt (fun t => (1-t) * discrepancy w X t x - |w 0 x| * cost w u X t x) d T ∧
      d ≤ 0 := by
  have db := h.b_rate x
  rw [← h.advect] at db
  have hd := ((db.sub_const (dx w 0 x)).fun_pow 2).fun_add
    ((h.flux_smooth.time_primitive T x).fun_pow 2)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hd
  refine ⟨_, (((hasDerivAt_id' T).const_sub 1).fun_mul hd).fun_sub
    ((h.density_smooth.time_primitive T x).const_mul |w 0 x|), ?_⟩
  have he := error_product (h.square_w hx) (show T ∈ Icc (0 : ℝ) 1 from
    ⟨h.time, by linarith only [h.brief]⟩) (dx w T (X T x) - dx w 0 x) (theta w X T x)
    (dx (dx u) T (X T x)) (dx w T (X T x))
  unfold density
  rw [← mul_assoc |w 0 x|]
  exact he

theorem error_bound (hx : x ∈ Icc a b) :
    (dx w T (X T x) - dx w 0 x) ^ 2 + theta w X T x ^ 2 ≤
      2 * |w 0 x| * cost w u X T x := by
  have he := decreasing h.time
    (f := fun t => (1-t) * discrepancy w X t x - |w 0 x| * cost w u X t x)
    (fun _ ht => (h.restrict ht).error_rate hx)
  have hz : discrepancy w X 0 x = 0 := by simp [discrepancy, h.final.initial, theta, primitive]
  have hz' : cost w u X 0 x = 0 := by simp [cost, primitive]
  rw [hz, hz'] at he
  have hn : 0 ≤ discrepancy w X T x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change discrepancy w X T x ≤ _
  linarith only [he, mul_le_mul_of_nonneg_right h.brief hn, hn]

end Window
end DeGregorio.Flat

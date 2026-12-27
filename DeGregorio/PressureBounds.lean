module
public import DeGregorio.SeriesLimit

/-!
# An absolute majorant for two spatial differentiations of pressure

For a single majorant c with summable (1+n)²cₙ, the same tensor square
controls all three series. The zero mode is harmless.
-/

@[expose] public section
namespace DeGregorio.Pressure

def envelope (c : ℕ → ℝ) (n : ℕ) := (1 + (n : ℝ)) ^ 2 * c n
def tensor (c : ℕ → ℝ) (z : ℕ × ℕ) := 2 * (envelope c z.1 * envelope c z.2)

private theorem cutoff_estimate (n m : ℕ) :
    ((min n m : ℕ) : ℝ) * (1 + |(n : ℝ) - m|) ≤ (1 + (n : ℝ)) * (1 + (m : ℝ)) := by
  rcases le_total n m with h|h
  · have he : (n : ℝ) ≤ m := by exact_mod_cast h
    rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr he)]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  · have he : (m : ℝ) ≤ n := by exact_mod_cast h
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr he)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem bound_three (u v p q C D : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (he : u * (1 + v) ≤ p * q)
    (z : ℝ) (hz : |z| ≤ C * D) {e : ℝ} (_he' : 0 ≤ e) (he'' : e ≤ (1 + v) ^ 2) :
    2 * u ^ 2 * e * |z| ≤ 2 * (p ^ 2 * C * (q ^ 2 * D)) := by
  have hs := pow_le_pow_left₀ (mul_nonneg hu (by linarith)) he 2
  calc
    _ ≤ 2 * u ^ 2 * (1 + v) ^ 2 * (C * D) :=
      mul_le_mul (mul_le_mul_of_nonneg_left he'' (by positivity)) hz
        (abs_nonneg _) (by positivity)
    _ = (2 * (C * D)) * (u * (1 + v)) ^ 2 := by ring
    _ ≤ (2 * (C * D)) * (p * q) ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem tensor_summable {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (h : Summable (envelope c)) :
    Summable (tensor c) := by
  have h₀ : 0 ≤ envelope c := fun n => mul_nonneg (sq_nonneg _) (hc n)
  exact (h.mul_of_nonneg h h₀ h₀).mul_left _

theorem pair_bounds {a b c : ℕ → ℝ} (h : ∀ n, |a n| + |b n| ≤ c n) (z : ℕ × ℕ) :
    ‖P₀ a b z‖ ≤ tensor c z ∧ ‖P₁ a b z‖ ≤ tensor c z ∧ ‖P₂ a b z‖ ≤ tensor c z := by
  rcases z with ⟨n,m⟩
  have hc (i : ℕ) : 0 ≤ c i := le_trans (by positivity) (h i)
  have hprod := mul_le_mul (h n) (h m) (by positivity) (hc n)
  have h₁ : |a n * a m + b n * b m| ≤ c n * c m := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    linarith only [hprod, mul_nonneg (abs_nonneg (a n)) (abs_nonneg (b m)),
      mul_nonneg (abs_nonneg (b n)) (abs_nonneg (a m))]
  have h₂ : |b n * a m - a n * b m| ≤ c n * c m := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul]
    linarith only [hprod, mul_nonneg (abs_nonneg (a n)) (abs_nonneg (a m)),
      mul_nonneg (abs_nonneg (b n)) (abs_nonneg (b m))]
  have hv := abs_nonneg ((n : ℝ) - m)
  have hv' := sq_nonneg |(n : ℝ) - m|
  have hb := bound_three _ _ _ _ _ _ (Nat.cast_nonneg _) hv (hc n) (hc m) (cutoff_estimate n m)
  simp only [P₂, P₁, P₀, dxEntry, valEntry, tensor, envelope, Real.norm_eq_abs]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((min n m : ℕ) : ℝ) ^ 2)]
    simpa only [mul_one] using hb _ h₁ (show (0 : ℝ) ≤ 1 by norm_num) (by linarith)
  · rw [abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg ((min n m : ℕ) : ℝ)), abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    exact hb _ h₂ hv (by linarith)
  · rw [abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * ((min n m : ℕ) : ℝ) ^ 2),
      abs_pow]
    linarith only [hb _ h₁ hv' (by linarith only [hv])]

theorem one_bounds {a c : ℕ → ℝ} (h : ∀ n, |a n| ≤ c n) (n : ℕ) :
    ‖(n : ℝ) * a n‖ ≤ envelope c n ∧ ‖moment a n‖ ≤ envelope c n := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hc : 0 ≤ c n := le_trans (abs_nonneg _) (h n)
  simp only [envelope, moment, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact ⟨mul_le_mul (by nlinarith) (h n) (abs_nonneg _) (by positivity),
    mul_le_mul (by nlinarith) (h n) (abs_nonneg _) (by positivity)⟩

end DeGregorio.Pressure

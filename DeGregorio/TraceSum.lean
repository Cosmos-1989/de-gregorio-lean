module
public import DeGregorio.TraceModes

/-!
# Summing the pressure trace by unit cells

The unweighted sequence of complex tails is absolutely summable.
Inverting the two indices costs exactly one frequency weight.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Finset
namespace DeGregorio.Trace

def triangle (u : ℝ → ℝ) (x : ℝ) (n k : ℕ) :=
  if k < n then coeffAt u x n else 0

theorem triangle_row (u : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    Summable (fun k => ‖triangle u x n k‖) ∧
      (∑' k, ‖triangle u x n k‖) = n * ‖coeff u n‖ := by
  have hs : ∀ k ∉ range n, ‖triangle u x n k‖ = 0 := by
    intro k hk
    simp [triangle,show ¬k < n from mt mem_range.mpr hk]
  refine ⟨summable_of_ne_finset_zero hs,?_⟩
  rw [tsum_eq_sum hs,sum_congr (g := fun _ => ‖coeff u n‖) rfl
    (fun k hk => by simp [triangle,mem_range.mp hk,mode_norm])]
  simp

variable {u : ℝ → ℝ}

theorem triangle_sum (hu : SmoothDatum u) (x : ℝ) :
    Summable (fun p : ℕ × ℕ => ‖triangle u x p.1 p.2‖) :=
  (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun n => (triangle_row u x n).1,(weighted hu).congr fun n => (triangle_row u x n).2.symm⟩

theorem tails (hu : SmoothDatum u) (x : ℝ) :
    Summable (fun k => ‖tail u x k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (triangle_sum hu x).prod_symm.prod
  exact norm_tsum_le_tsum_norm (cut_sum hu x k).norm

theorem cell_exchange (hu : SmoothDatum u) (x t : ℝ) :
    (∑' k, tail u x k * cell k t) =
      ∑' n : ℕ, (n:ℂ) * coeffAt u x n * ∫ v in (0:ℝ)..1, Fourier.basis n (t*v) := by
  let S := fun n k => triangle u x n k * cell k t
  have hs : Summable (Function.uncurry S) :=
    .of_norm_bounded (triangle_sum hu x) (fun p => by
      change ‖triangle u x p.1 p.2 * cell p.2 t‖ ≤ ‖triangle u x p.1 p.2‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cell_norm _ _))
  have he (k : ℕ) : tail u x k * cell k t = ∑' n, S n k := by
    rw [tail,← tsum_mul_right]
    rfl
  simp_rw [he]
  rw [hs.tsum_comm]
  refine tsum_congr (fun n => ?_)
  have hz : ∀ k ∉ range n, S n k = 0 := by
    intro k hk
    simp [S,triangle,show ¬k < n from mt mem_range.mpr hk]
  rw [tsum_eq_sum hz,sum_congr (g := fun k => coeffAt u x n * cell k t) rfl
    (fun k hk => by simp [S,triangle,mem_range.mp hk]),← mul_sum,cell_sum]
  ring

theorem integrate_series {F : ℕ → ℝ → ℂ} {c : ℕ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : Summable c) (hm : ∀ n, Continuous (F n)) (hb : ∀ n t, ‖F n t‖ ≤ c n) :
    HasSum (fun n => ∫ t in a..b, F n t) (∫ t in a..b, ∑' n, F n t) := by
  have hi (n : ℕ) : IntegrableOn (F n) (Set.Ioc a b) :=
    (hm n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Summable (fun n => ∫ t in Set.Ioc a b, ‖F n t‖) := by
    refine .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (hc.mul_right |b-a|)
    rw [← intervalIntegral.integral_of_le hab]
    exact (le_abs_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := b) (f := fun t => ‖F n t‖) (C := c n)
      (fun t _ => by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hb n t))
  simp only [intervalIntegral.integral_of_le hab]
  exact hasSum_integral_of_summable_integral_norm hi hs

end DeGregorio.Trace

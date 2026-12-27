module
public import DeGregorio.LogOrientations

/-!
# The tails of the symmetrized kernels

One orientation uses the vanishing Taylor coefficients. In the
other orientation polynomial growth suffices. Both give the same
exponential decay in positive displacement.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

namespace Correction
variable {m : ℕ} {P : ℝ → ℝ} (c : Correction m P)
include c

theorem forward_bound {h : ℝ} (hh : log 2 ≤ h) :
    |oriented m P h| ≤ 2 * exp ((-1/2)*h) := by
  have ht : exp (-h) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((log_le_iff_le_exp (by norm_num)).mp hh)
  rw [oriented,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (c.little (exp_pos _).le ht) (exp_pos _).le).trans_eq ?_
  rw [show (-1/2)*h = -h/2 by ring, ← index_exp m h]
  ring

theorem reverse_bound {h : ℝ} (hh : log 2 ≤ h) :
    |oriented m P (-h)| ≤ 3 * exp ((-1/2)*h) := by
  have he := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp hh
  have hx : 1 ≤ exp h := by linarith
  have hl : |log (1-exp h)| ≤ exp h ^ m := by
    rw [← log_neg_eq_log (1-exp h),neg_sub,abs_of_nonneg (log_nonneg (by linarith))]
    exact (log_le_sub_one_of_pos (by linarith : 0 < exp h-1)).trans
      ((show exp h-1-1 ≤ exp h by linarith).trans (le_self_pow₀ hx (Nat.ne_of_gt c.pos)))
  have hp : |reduced P (exp h)| ≤ 3 * exp h ^ m := by
    refine (abs_add_le _ _).trans ((add_le_add hl (c.bound _ hx)).trans_eq ?_)
    ring
  rw [oriented,neg_neg,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← exp_natCast_mul, ← exp_add,
    show index m * -h + (m:ℝ)*h = (-1/2)*h by unfold index; ring]

theorem combo_bound (b : ℝ) {h : ℝ} (hh : log 2 ≤ h) :
    |combo m P b h| ≤ (2+|b| * 3) * exp ((-1/2)*h) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,add_mul,mul_assoc (|b|)]
  exact add_le_add (c.forward_bound hh)
    (mul_le_mul_of_nonneg_left (c.reverse_bound hh) (abs_nonneg _))

theorem combo_far (b : ℝ) : Tendsto (combo m P b) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1/2:ℝ) < 0))
  refine squeeze_zero_norm' (a := fun h => (2+|b| * 3) * exp ((-1/2)*h)) ?_
    (by simpa only [Function.comp_def,id_eq,mul_zero] using he.const_mul (2+|b| * 3))
  filter_upwards [eventually_ge_atTop (log 2)] with h hh
  rw [norm_eq_abs]
  exact c.combo_bound b hh

theorem combo_integrable (b : ℝ) : IntegrableOn (combo m P b) (Ioi 0) := by
  have hz : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [← Ioc_union_Ioi_eq_Ioi hz,integrableOn_union]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mp (c.local_integrable b hz), ?_⟩
  refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) (log 2)).integrable.const_mul
    (2+|b| * 3)).mono' (c.combo_meas b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with h hh
  rw [norm_eq_abs]
  exact c.combo_bound b (mem_Ioi.mp hh).le

end Correction
end DeGregorio.Ray

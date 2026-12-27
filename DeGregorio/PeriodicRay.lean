module
public import DeGregorio.TwoWindows
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# A nonnegative periodic density seen from a ray

One window contains at least a full period. The second contains at
most seventeen. The different powers in the profile normalization
make the separation strict.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Ray

def mass (L : ℝ) (n : ℝ → ℝ) := ∫ x in (0 : ℝ)..L, n x

def gap (L : ℝ) := 1 / (2*L)^(5/2 : ℝ) - 17 / (16*L)^(5/2 : ℝ)

theorem gap_pos {L : ℝ} (hl : 0 < L) : 0 < gap L := by
  have ha : 0 < 2*L := by positivity
  have hb : 0 < 16*L := by positivity
  have hs : 17*(2*L)^2 < (16*L)^2 := by nlinarith [sq_pos_of_pos hl]
  rw [gap, sub_pos, div_lt_div_iff₀ (by positivity) (by positivity),
    show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add ha, Real.rpow_add hb,
    Real.rpow_ofNat,Real.rpow_ofNat, one_mul, ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hs (rpow_pos_of_pos ha (1/2))).trans_le
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le (by linarith) (by norm_num))
      (sq_nonneg _))

theorem mass_mono {n : ℝ → ℝ} (hn : Continuous n) (hp : ∀ x, 0 ≤ n x) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : mass a n ≤ mass b n :=
  intervalIntegral.integral_mono_interval le_rfl ha hab (Eventually.of_forall hp)
    (hn.intervalIntegrable _ _)

theorem periods {L : ℝ} {n : ℝ → ℝ} (hn : Continuous n) (hp : Function.Periodic n L) :
    mass (17*L) n = 17 * mass L n := by
  have he := hp.intervalIntegral_add_zsmul_eq (17 : ℤ) 0 (fun x y => hn.intervalIntegrable x y)
  norm_num [zsmul_eq_mul] at he
  exact he

theorem short_profile {L t : ℝ} (hl : 0 < L) {n : ℝ → ℝ} (hn : Continuous n)
    (hp : ∀ x, 0 ≤ n x) (ht : t ∈ Ioc (log L) (log (2*L))) :
    mass L n / (2*L)^(5/2 : ℝ) ≤ profile (5/2) n t := by
  have h₁ := (log_le_iff_le_exp hl).mp ht.1.le
  have h₂ := (le_log_iff_exp_le (by positivity : 0 < 2*L)).mp ht.2
  exact div_le_div₀ (intervalIntegral.integral_nonneg (exp_pos _).le (fun x _ => hp x))
    (mass_mono hn hp hl.le h₁) (by positivity)
    (Real.rpow_le_rpow (exp_pos _).le h₂ (by norm_num))

theorem long_profile {L t : ℝ} (hl : 0 < L) {n : ℝ → ℝ} (hn : Continuous n)
    (hp : ∀ x, 0 ≤ n x) (hper : Function.Periodic n L)
    (ht : t ∈ Ioc (log (16*L)) (log (17*L))) :
    profile (5/2) n t ≤ (17 * mass L n) / (16*L)^(5/2 : ℝ) := by
  have h₁ := (log_le_iff_le_exp (by positivity : 0 < 16*L)).mp ht.1.le
  have h₂ := (le_log_iff_exp_le (by positivity : 0 < 17*L)).mp ht.2
  rw [← periods hn hper]
  exact div_le_div₀ (intervalIntegral.integral_nonneg (show 0 ≤ 17 * L by positivity)
    (fun x _ => hp x)) (mass_mono hn hp (exp_pos _).le h₂) (by positivity)
    (Real.rpow_le_rpow (by positivity) h₁ (by norm_num))

theorem periodic_profile {L : ℝ} (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ → ℝ, Continuous n → Function.Periodic n L →
      (∀ x, 0 ≤ n x) → ENNReal.ofReal (C * (mass L n)^2) ≤ D (profile (5/2) n) := by
  obtain ⟨K,hK,h⟩ := two_windows (Real.log_lt_log hl (show L < 2*L by linarith))
    (Real.log_lt_log (by positivity) (show 2*L < 16*L by linarith))
    (Real.log_lt_log (by positivity) (show 16*L < 17*L by linarith))
  have hg := gap_pos hl
  refine ⟨K * gap L ^ 2,by positivity, fun n hn hper hp => ?_⟩
  have hm : 0 ≤ mass L n := intervalIntegral.integral_nonneg hl.le (fun x _ => hp x)
  rw [mul_assoc, ← mul_pow]
  refine h _ _ (mul_nonneg hg.le hm) (fun t ht v hv => ?_)
  refine le_trans ?_ (sub_le_sub (short_profile hl hn hp ht) (long_profile hl hn hp hper hv))
  exact le_of_eq (by unfold gap; ring)

end DeGregorio.Ray

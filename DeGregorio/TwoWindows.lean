module
public import DeGregorio.RayForms

/-!
# A lower bound from comparing two windows of logarithmic scales
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

theorem k_nonneg (h : ℝ) : 0 ≤ k h :=
  div_nonneg (cosh_pos _).le (mul_nonneg (by norm_num) (sq_nonneg _))

theorem k_pos {h : ℝ} (hh : h ≠ 0) : 0 < k h :=
  div_pos (cosh_pos _) (mul_pos (by norm_num)
    (sq_pos_of_ne_zero (sinh_ne_zero.mpr (div_ne_zero hh (by norm_num)))))

theorem k_cont {h : ℝ} (hh : h ≠ 0) : ContinuousAt k h := by
  unfold k
  exact (by fun_prop : Continuous (fun x : ℝ => cosh (x/2))).continuousAt.div₀
    (by fun_prop) (mul_ne_zero (by norm_num) (pow_ne_zero _
      (sinh_ne_zero.mpr (div_ne_zero hh (by norm_num)))))

theorem k_window {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc a b, ∀ v ∈ Ioc c d, C ≤ k (t-v) := by
  have hn (x : ℝ) (hx : x ∈ Icc (a-d) (b-c)) : x ≠ 0 := (hx.2.trans_lt (sub_neg.mpr hbc)).ne
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (sub_le_sub hab.le hcd.le))
    (show ContinuousOn k (Icc (a-d) (b-c)) from fun x hx => (k_cont (hn x hx)).continuousWithinAt)
  exact ⟨k x,k_pos (hn x hx),fun t ht v hv =>
    hmin ⟨sub_le_sub ht.1.le hv.2,sub_le_sub ht.2 hv.1.le⟩⟩

theorem window_charge {a b : ℝ} {F : ℝ → ℝ≥0∞} {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ t ∈ Ioc a b, ENNReal.ofReal M ≤ F t) :
    ENNReal.ofReal (M * (b-a)) ≤ ∫⁻ t, F t := by
  rw [ENNReal.ofReal_mul hm, ← Real.volume_Ioc, ← setLIntegral_const]
  exact (setLIntegral_mono' measurableSet_Ioc h).trans (setLIntegral_le_lintegral _ _)

theorem two_windows {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℝ) (m : ℝ), 0 ≤ m →
      (∀ t ∈ Ioc a b, ∀ v ∈ Ioc c d, m ≤ F t - F v) →
        ENNReal.ofReal (C * m^2) ≤ D F := by
  obtain ⟨K,hK,hk⟩ := k_window hab hbc hcd
  refine ⟨K*(d-c)*(b-a), by have := sub_pos.mpr hab; have := sub_pos.mpr hcd; positivity,
    fun F m hm he => ?_⟩
  rw [show K*(d-c)*(b-a)*m^2 = (m^2*K)*(d-c)*(b-a) by ring]
  apply window_charge (mul_nonneg (mul_nonneg (sq_nonneg _) hK.le) (sub_nonneg.mpr hcd.le))
  intro t ht
  apply window_charge (mul_nonneg (sq_nonneg _) hK.le)
  intro v hv
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ hm (he t ht v hv) _)
    (hk t ht v hv) hK.le (sq_nonneg _))

end DeGregorio.Ray

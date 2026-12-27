module
public import DeGregorio.RegularRows
public import DeGregorio.RayClasses

/-!
# Lipschitz estimates in the logarithmic coordinate

Factor the change of the transformed value into a change of scale
and a change in the input density. In each of the two classes the
possibly large scale factor is harmless where the density changes.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Ray

theorem UniformLip.of_local {X : ℝ → ℝ} (x : Decay X) {A : ℝ}
    (h : ∀ t : ℝ, ∀ s ∈ Icc (0:ℝ) 1, |X (t+s) - X t| ≤ A*s) : UniformLip X := by
  obtain ⟨M,hM⟩ := x.bounded
  have hm := (abs_nonneg _).trans (hM 0)
  have he (t s : ℝ) (hs : 0 ≤ s) : |X (t+s) - X t| ≤ max A (2*M) * s := by
    rcases le_total s 1 with hl|hl
    · exact (h t s ⟨hs,hl⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (hM _) (hM _)).trans ?_
    rw [← two_mul]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (le_max_of_le_right
      (by positivity)) hl)
  refine ⟨max A (2*M),fun t s => ?_⟩
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    exact he _ _ hs
  rw [abs_of_nonpos hs,abs_sub_comm]
  simpa only [add_neg_cancel_right] using he (t+s) (-s) (neg_nonneg.mpr hs)

theorem scale_lip {α L K : ℝ} {n : ℝ → ℝ} (a : Admissible α n)
    (ha : 1 ≤ α) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|)
    (hc : ∀ t : ℝ, ∀ h ∈ Icc (0:ℝ) 1, n (exp (t+h)) ≠ n (exp t) →
      exp ((2-α)*(t+h)) ≤ K) : UniformLip (transformed α n) := by
  obtain ⟨B,hB⟩ := a.value.bounded
  have hb := (abs_nonneg _).trans (hB 0)
  apply UniformLip.of_local a.value (A := L*K + (α-1)*B)
  intro t h hh
  have hp := hh.1
  have ht := exp_pos t
  have hv := exp_pos (t+h)
  have hd : exp t ≤ exp (t+h) := exp_le_exp.mpr (le_add_of_nonneg_right hp)
  have he : exp ((1-α)*(t+h)) * |n (exp (t+h)) - n (exp t)| ≤ L*K*h := by
    by_cases hn : n (exp (t+h)) = n (exp t)
    · rw [hn,sub_self,abs_zero,mul_zero]
      positivity
    have h₁ := hl (exp (t+h)) (exp t) hv.le ht.le
    rw [abs_of_nonneg (sub_nonneg.mpr hd)] at h₁
    have h₂ : exp (t+h) - exp t ≤ exp (t+h) * h := by
      have hr := mul_le_mul_of_nonneg_left (add_one_le_exp (-h)) hv.le
      rw [← exp_add,add_neg_cancel_right] at hr
      linarith
    have hu := mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ hL))
      (exp_pos ((1-α)*(t+h))).le
    refine hu.trans ?_
    rw [show exp ((1-α)*(t+h)) * (L * (exp (t+h) * h)) =
        L * (exp ((1-α)*(t+h)) * exp (t+h)) * h by ring,
      ← exp_add,show (1-α)*(t+h)+(t+h) = (2-α)*(t+h) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc t h hh hn) hL) hp
  have hs : |exp ((1-α)*h)-1| ≤ (α-1)*h := by
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hp)))]
    linarith [add_one_le_exp ((1-α)*h)]
  have hi := mul_le_mul hs (hB t) (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr ha) hp)
  have hj : transformed α n (t+h) - transformed α n t =
      exp ((1-α)*(t+h)) * (n (exp (t+h))-n (exp t)) +
      (exp ((1-α)*h)-1) * transformed α n t := by
    unfold transformed
    rw [mul_add,exp_add]
    ring
  rw [hj]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  exact (add_le_add he hi).trans_eq (by ring)

theorem compact_lip {n : ℝ → ℝ} {R L : ℝ} (a : Admissible (3/2) n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (hL : 0 ≤ L)
    (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|) :
    UniformLip (transformed (3/2) n) := by
  apply scale_lip a (by norm_num) hL (exp_pos ((2-3/2)*(log R+1))).le hl
  intro t h hh hn
  have ht : exp t < R := by
    by_contra! hu
    exact hn ((hz _ (hu.trans (exp_le_exp.mpr (le_add_of_nonneg_right hh.1)))).trans
      (hz _ hu).symm)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add ((lt_log_iff_exp_lt hR).mpr ht).le hh.2) (by norm_num))

theorem gap_lip {n : ℝ → ℝ} {d L : ℝ} (a : Admissible (5/2) n)
    (hd : 0 < d) (hz : ∀ x ∈ Icc 0 d, n x = 0) (hL : 0 ≤ L)
    (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|) :
    UniformLip (transformed (5/2) n) := by
  apply scale_lip a (by norm_num) hL (exp_pos ((2-5/2)*log d)).le hl
  intro t h hh hn
  have ht : d < exp (t+h) := by
    by_contra! hu
    exact hn ((hz _ ⟨(exp_pos _).le,hu⟩).trans
      (hz _ ⟨(exp_pos _).le,(exp_le_exp.mpr (le_add_of_nonneg_right hh.1)).trans hu⟩).symm)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    ((log_lt_iff_lt_exp hd).mpr ht).le (by norm_num))

end DeGregorio.Ray

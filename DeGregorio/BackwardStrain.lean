module
public import DeGregorio.Passage

/-!
# Earlier strain in terms of the terminal strain

The comparison uses physical time, with the final time fixed. In the
linear comparison the coefficient is extended continuously by clamping
the comparison curve past the final time.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
open Flat

def reference (s q t : ℝ) := q / (1 + (s-t)*q/2)

theorem denom_pos {q t s : ℝ} (hq : 0 ≤ q) (ht : t ≤ s) : 0 < 1 + (s-t)*q/2 := by
  have h := sub_nonneg.mpr ht
  positivity

theorem ref_rate {q t s : ℝ} (hq : 0 ≤ q) (ht : t ≤ s) :
    HasDerivAt (reference s q) (reference s q t ^ 2 / 2) t := by
  have hd := ((((hasDerivAt_id' t).const_sub s).mul_const q).div_const 2).const_add 1
  refine ((hasDerivAt_const t q).fun_div hd (denom_pos hq ht).ne').congr_deriv ?_
  unfold reference
  rw [div_pow]
  ring

namespace RiccatiUpper
variable {Q : ℝ → ℝ} {m a b : ℝ} (h : RiccatiUpper Q m a b)
include h

theorem earlier (hab : a ≤ b) (hc : Continuous Q)
    (hq : ∀ t ∈ Icc a b, 1 ≤ Q t) :
    reference b (Q b) a - m^2/2 * (b-a) ≤ Q a := by
  have hp := zero_le_one.trans (hq b (right_mem_Icc.mpr hab))
  let R := reference b (Q b)
  let D := fun t => Q t - R t + m^2/2*(b-t)
  let c := fun t => (Q t + R (min t b)) / 2
  have cc : Continuous c := by
    have hr : Continuous (fun t => R (min t b)) :=
      continuous_const.div (by fun_prop)
        (fun t => (denom_pos hp (min_le_right t b)).ne')
    exact (hc.add hr).div_const 2
  have he := linear_comparison (f := D) hab cc (fun t ht => by
    obtain ⟨d,hd,hg⟩ := h t ht
    refine ⟨_, (hd.fun_sub (ref_rate hp ht.2)).fun_add
      (((hasDerivAt_id' t).const_sub b).const_mul (m^2/2)), ?_⟩
    have hr : 0 ≤ R t := div_nonneg hp (denom_pos hp ht.2).le
    have hn := mul_nonneg (add_nonneg (zero_le_one.trans (hq t ht)) hr)
      (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr ht.2))
    change d - R t ^ 2 / 2 + _ ≤ _
    dsimp only [D,c]
    rw [min_eq_left ht.2]
    linarith only [hg, hn])
  have hz : D b = 0 := by simp [D,R,reference]
  rw [hz] at he
  have hv := nonneg_of_mul_nonneg_right he (exp_pos _)
  change 0 ≤ Q a - reference b (Q b) a + _ at hv
  linarith only [hv]

theorem earlier_integral (hab : a ≤ b) (hc : Continuous Q)
    (hq : ∀ t ∈ Icc a b, 1 ≤ Q t) :
    2 * log (1 + (b-a)*Q b/2) - m^2*(b-a)^2/4 ≤ ∫ t in a..b, Q t := by
  have hp := zero_le_one.trans (hq b (right_mem_Icc.mpr hab))
  let A := fun t => 2 * log (1 + (b-t)*Q b/2) - m^2*(b-t)^2/4
  have he := integral_le_boundary hab (f := fun t => -Q t) (g := A)
    hc.neg.continuousOn (fun t ht => by
      have db := (hasDerivAt_id' t).const_sub b
      have hd := (((db.mul_const (Q b)).div_const 2).const_add 1).log (denom_pos hp ht.2).ne'
      refine ⟨_, (hd.const_mul 2).fun_sub (((db.fun_pow 2).const_mul (m^2)).div_const 4), ?_⟩
      have hr := (h.restrict ht.1 le_rfl).earlier ht.2 hc
        (fun _ hs => hq _ (Icc_subset_Icc_left ht.1 hs))
      unfold reference at hr
      norm_num
      rw [show 2 * (-Q b / 2 / (1 + (b - t) * Q b / 2)) =
        -(Q b / (1 + (b - t) * Q b / 2)) by ring]
      linarith only [hr])
  rw [intervalIntegral.integral_neg, show A b = 0 by simp [A]] at he
  exact (by linarith only [he] : A a ≤ ∫ t in a..b, Q t)

theorem past_one (hab : a ≤ b) (hc : Continuous Q) (ht : b-a ≤ horizon m)
    (hq : 2 < Q b) : 1 < Q a := by
  have hf : (2^2 + m^2) / 2 * (b-a) ≤ 2 - 1 := by
    unfold horizon at ht
    rw [le_div_iff₀ (by positivity)] at ht
    have h₀ := mul_nonneg (sub_nonneg.mpr hab) (sq_nonneg m)
    linarith only [ht,h₀,hab]
  exact lt_of_not_ge fun hn =>
    hq.not_ge ((h.compare hab hc hn zero_le_one hf).trans (by linarith only [hf]))

end RiccatiUpper
end DeGregorio

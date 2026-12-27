module
public import DeGregorio.Interval
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A one-sided comparison for strain along a particle

An integrating factor compares the strain to an affine supersolution
even when the strain is negative and large in absolute value.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio

theorem linear_comparison {a b : ℝ} (hab : a ≤ b) {f c : ℝ → ℝ} (hc : Continuous c)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt f d t ∧ d ≤ c t * f t) :
    f b ≤ exp (∫ t in a..b, c t) * f a := by
  let I := fun t => ∫ v in a..t, c v
  have he := integral_le_boundary hab (f := fun _ => 0)
    (g := fun t => -(exp (-I t) * f t)) continuousOn_const (fun t ht => by
      obtain ⟨d,h₁,h₂⟩ := hd t ht
      have hI : HasDerivAt I (c t) t := intervalIntegral.integral_hasDerivAt_right
        (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
      refine ⟨_, (hI.fun_neg.exp.fun_mul h₁).fun_neg, ?_⟩
      linarith only [mul_le_mul_of_nonneg_left h₂ (exp_pos (-I t)).le])
  rw [intervalIntegral.integral_zero, show I a = 0 by simp [I], neg_zero, exp_zero, one_mul,
    exp_neg, ← div_eq_inv_mul] at he
  rw [mul_comm, ← div_le_iff₀ (exp_pos _)]
  exact (by linarith only [he] : f b / exp (I b) ≤ f a)

def RiccatiUpper (Q : ℝ → ℝ) (m a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∃ d, HasDerivAt Q d t ∧ d ≤ (Q t ^ 2 + m ^ 2) / 2

namespace RiccatiUpper
variable {Q : ℝ → ℝ} {m a b : ℝ} (h : RiccatiUpper Q m a b)
include h

theorem restrict {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) : RiccatiUpper Q m x y :=
  fun _ ht => h _ (Icc_subset_Icc hx hy ht)

theorem compare (hab : a ≤ b) (hc : Continuous Q)
    {p q : ℝ} (hq : Q a ≤ q) (hn : 0 ≤ q)
    (ht : (p ^ 2 + m ^ 2) / 2 * (b-a) ≤ p-q) :
    Q b ≤ q + (p ^ 2 + m ^ 2) / 2 * (b-a) := by
  let k := (p ^ 2 + m ^ 2) / 2
  let B := fun t => q + k * (t-a)
  have hk : 0 ≤ k := by unfold k; positivity
  have he := linear_comparison (f := fun t => Q t - B t) (c := fun t => (Q t + B t) / 2)
    hab (by unfold B; fun_prop) (fun t hs => by
      obtain ⟨d,hd,hu⟩ := h t hs
      have hB : HasDerivAt B k t := by
        simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const a).const_mul k).const_add q)
      have hb : B t ≤ p := by
        have h₁ := mul_le_mul_of_nonneg_left (sub_le_sub hs.2 (le_refl a)) hk
        exact le_trans (add_le_add_right h₁ _) (by unfold k; linarith only [ht])
      have h₀ : 0 ≤ B t := add_nonneg hn (mul_nonneg hk (sub_nonneg.mpr hs.1))
      refine ⟨_, hd.fun_sub hB, ?_⟩
      unfold k
      linarith only [hu, pow_le_pow_left₀ h₀ hb 2])
  have ha : Q a - B a ≤ 0 := by simpa [B] using hq
  exact sub_nonpos.mp (he.trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ha))

end RiccatiUpper
end DeGregorio

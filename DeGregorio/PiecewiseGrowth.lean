module
public import DeGregorio.Switching

/-! # Gronwall control across an arbitrary number of downward jumps -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


theorem joint_switches {T C : ℝ} {i : ℝ → ℕ} {F P : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (ht : 0 ≤ T) (hT : T ≤ 1)
    (hi : MonotoneOn i (Icc 0 T)) (h₀ : i 0 = 0)
    (hC : 0 ≤ C) (hc : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hj : ∀ n t, t ∈ Icc 0 T → i t ≤ n → F (n+1) t ≤ F n t)
    (he : 0 ≤ F (i T) T) (hg : IntervalIntegrable G volume 0 T)
    (hg' : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (hp : ∀ n, IntervalIntegrable (P n) volume 0 T)
    (hp' : ∀ t ∈ Icc 0 T, 0 ≤ P (i t) t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt (F (i t)) d t ∧
      d + P (i t) t ≤ C*F (i t) t + G t) :
    F (i T) T + (∫ t in (0:ℝ)..T, P (i t) t) ≤ exp C * (F 0 0 + ∫ t in (0:ℝ)..T, G t) := by
  let W (t : ℝ) := exp (-C*t)
  let L (t : ℝ) := G t - exp (-C)*P (i t) t
  let E (n : ℕ) (t : ℝ) := W t*F n t
  let H (n : ℕ) (t : ℝ) := E n t - ∫ s in (0:ℝ)..t, L s
  have hiP := scheduled_integral ht hi hp
  have hiL : IntervalIntegrable L volume 0 T := hg.sub (hiP.const_mul _)
  have hcL : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, L s) (Icc 0 T) := by
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hiL left_mem_uIcc
  have hcE (n : ℕ) : ContinuousOn (E n) (Icc 0 T) :=
    (show Continuous W by unfold W; fun_prop).continuousOn.mul (hc n)
  have dh (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∃ d : ℝ, HasDerivAt (E (i s)) d s ∧ d ≤ L s := by
    obtain ⟨d,hd',h₁⟩ := hd s hs
    have hw : HasDerivAt W (W s*(-C)) s := by
      simpa only [W,mul_one] using ((hasDerivAt_id' s).const_mul (-C)).exp
    refine ⟨_,hw.mul hd',?_⟩
    have hs' := Ioo_subset_Icc_self hs
    have hw₁ : W s ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hC) hs.1.le)
    have hw₂ : exp (-C) ≤ W s := exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_left (hs.2.le.trans hT) hC])
    unfold L
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ W s from (exp_pos _).le),
      mul_le_mul_of_nonneg_right hw₁ (hg' s hs'),mul_le_mul_of_nonneg_right hw₂ (hp' s hs')]
  have hb : H (i T) T ≤ H 0 0 := by
    refine switched_bound ht hi h₀ (fun n => (hcE n).sub hcL)
      (fun n t hh hu => sub_le_sub (mul_le_mul_of_nonneg_left (hj n t hh hu) (exp_pos (-C*t)).le) le_rfl) ?_
    intro n a t ha hat ht' hfix
    have hs : Icc a t ⊆ Icc 0 T := Icc_subset_Icc ha ht'
    have hd' (s : ℝ) (hx : s ∈ Ioo a t) :
        HasDerivAt (E n) (deriv (E n) s) s ∧ deriv (E n) s ≤ L s := by
      obtain ⟨d,hh,h₁⟩ := dh s ⟨ha.trans_lt hx.1,hx.2.trans_le ht'⟩
      rw [hfix s hx] at hh
      rw [hh.deriv]
      exact ⟨hh,h₁⟩
    have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hiL
    have hh := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hat
      ((hcE n).mono hs) (fun s h => (hd' s h).1.hasDerivWithinAt) (φ:=L)
      (hi'.mono_set hs) (fun s h => (hd' s h).2)
    have hu := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
        (hi'.mono_set (Icc_subset_Icc_right (hat.trans ht'))))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hat).mpr (hi'.mono_set hs))
    unfold H
    linarith only [hu,hh]
  simp only [H,E,W,mul_zero,exp_zero,one_mul,intervalIntegral.integral_same,sub_zero] at hb
  unfold L at hb
  rw [intervalIntegral.integral_sub hg (hiP.const_mul _),
    intervalIntegral.integral_const_mul,exp_neg] at hb
  rw [← inv_mul_le_iff₀ (exp_pos C)]
  have hw : (exp C)⁻¹ ≤ exp (-C*T) := by
    rw [← exp_neg]
    exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hT hC])
  linarith only [hb,mul_le_mul_of_nonneg_right hw he]

theorem controlled_switches {T C : ℝ} {i : ℝ → ℕ} {F P : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    (ht : 0 ≤ T) (hT : T ≤ 1)
    (hi : MonotoneOn i (Icc 0 T)) (h₀ : i 0 = 0)
    (hC : 0 ≤ C) (hc : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hj : ∀ n t, t ∈ Icc 0 T → i t ≤ n → F (n+1) t ≤ F n t)
    (he : 0 ≤ F (i T) T) (hg : IntervalIntegrable G volume 0 T)
    (hg' : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (hp : ∀ n, IntervalIntegrable (P n) volume 0 T)
    (hp' : ∀ t ∈ Icc 0 T, 0 ≤ P (i t) t)
    (hd : ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt (F (i t)) d t ∧
      d + P (i t) t ≤ C*F (i t) t + G t) :
    (∫ t in (0:ℝ)..T, P (i t) t) ≤ exp C * (F 0 0 + ∫ t in (0:ℝ)..T, G t) := by
  exact (le_add_of_nonneg_left he).trans
    (joint_switches ht hT hi h₀ hC hc hj he hg hg' hp hp' hd)

end DeGregorio.Material

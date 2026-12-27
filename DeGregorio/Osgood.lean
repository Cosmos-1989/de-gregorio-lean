module
public import DeGregorio.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The running Osgood inequality in Section 11

Work on an arbitrary compact subinterval of the lifespan. Only the integral
majorant is differentiated. No derivative of the running maximum is needed.
-/

@[expose] public section
open Set Real MeasureTheory Filter
namespace DeGregorio.Continuation

private theorem log_growth {t C : ℝ} (ht : 0 ≤ t) (G : ℝ → ℝ)
    (hc : ContinuousOn G (Icc 0 t)) (hl : ∀ s ∈ Icc 0 t, 1 ≤ G s)
    (hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt G d s ∧ d ≤ C * (G s * (1 + log (G s)))) :
    G t ≤ exp ((1 + log (G 0)) * exp (C * t) - 1) := by
  have hg s hs : 0 < G s := lt_of_lt_of_le zero_lt_one (hl s hs)
  have hg' s (hs : s ∈ Icc 0 t) : 0 < 1 + log (G s) := by linarith [log_nonneg (hl s hs)]
  let F := fun s => log (1 + log (G s))
  have hFc : ContinuousOn F (Icc 0 t) :=
    (continuousOn_const.add (hc.log (fun s hs => (hg s hs).ne'))).log
      (fun s hs => (hg' s hs).ne')
  have hFd : ∀ s ∈ Ioo 0 t, HasDerivAt F (deriv F s) s ∧ deriv F s ≤ C := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨d, hd', he⟩ := hd s hs
    have h : HasDerivAt F (d / G s / (1 + log (G s))) s :=
      ((hd'.log (hg s hs').ne').const_add 1).log (hg' s hs').ne'
    rw [h.deriv]
    refine ⟨h, ?_⟩
    rw [div_le_iff₀ (hg' s hs'), div_le_iff₀ (hg s hs')]
    linarith only [he]
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht hFc
    (fun s hs => (hFd s hs).1.hasDerivWithinAt)
    (φ := fun _ => C) (continuousOn_const.integrableOn_Icc) (fun s hs => (hFd s hs).2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  unfold F at h
  have h₁ := hg' 0 (left_mem_Icc.mpr ht)
  have h₂ := hg' t (right_mem_Icc.mpr ht)
  have h₃ : log (1 + log (G t)) ≤ log (1 + log (G 0)) + C * t := by linarith only [h]
  have h₄ := (log_le_iff_le_exp h₂).mp h₃
  rw [exp_add, exp_log h₁] at h₄
  apply (log_le_iff_le_exp (hg t (right_mem_Icc.mpr ht))).mp
  linarith only [h₄]

/-- After absorption, the end-time bound is uniform in the running maximum R.
The integral retains R(s) at the integration variable. -/
theorem osgood {t C : ℝ} (ht : 0 ≤ t) (hC : 1 ≤ C)
    (R : ℝ → ℝ) (hc : ContinuousOn R (Icc 0 t))
    (hl : ∀ s ∈ Icc 0 t, 1 ≤ R s)
    (h : ∀ s ∈ Icc 0 t, R s ≤ C * (1 + ∫ v in (0 : ℝ)..s, R v * (1 + log (R v)))) :
    R t ≤ exp ((1 + log C) * exp (C * t) - 1) := by
  let f := fun v => R v * (1 + log (R v))
  let G := fun s => C * (1 + ∫ v in (0 : ℝ)..s, f v)
  have hr s hs : 0 < R s := lt_of_lt_of_le zero_lt_one (hl s hs)
  have cf : ContinuousOn f (Icc 0 t) :=
    hc.mul (continuousOn_const.add (hc.log fun s hs => (hr s hs).ne'))
  have cp : ContinuousOn (fun s => ∫ v in (0 : ℝ)..s, f v) (Icc 0 t) := by
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval'
        (cf.intervalIntegrable_of_Icc (μ := volume) ht) left_mem_uIcc
  have cg : ContinuousOn G (Icc 0 t) := continuousOn_const.mul (continuousOn_const.add cp)
  have hg s hs : R s ≤ G s := h s hs
  have hd : ∀ s ∈ Ioo 0 t, ∃ d, HasDerivAt G d s ∧ d ≤ C * (G s * (1 + log (G s))) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have cs := cf.mono Ioo_subset_Icc_self
    have di := intervalIntegral.integral_hasDerivAt_right
      ((cf.mono (Icc_subset_Icc le_rfl hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
      (cs.stronglyMeasurableAtFilter isOpen_Ioo s hs)
      (cs.continuousAt (isOpen_Ioo.mem_nhds hs))
    refine ⟨_, (di.const_add 1).const_mul C, ?_⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hg s hs')
      (add_le_add_right (log_le_log (hr s hs') (hg s hs')) 1)
      (by linarith [log_nonneg (hl s hs')]) ((hr s hs').le.trans (hg s hs'))) (by linarith)
  have hG0 : G 0 = C := by simp [G]
  have he := log_growth ht G cg (fun s hs => (hl s hs).trans (hg s hs)) hd
  rw [hG0] at he
  exact (hg t (right_mem_Icc.mpr ht)).trans he

end DeGregorio.Continuation

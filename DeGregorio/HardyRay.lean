module
public import DeGregorio.HardyTail

/-! # Hardy control on a half-line, with arbitrary zeros in the interior -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher

variable {f : ℝ → ℝ} {a b B : ℝ}

theorem start_pi (hp : Flux.Profile f B) : start f B ≤ π := by
  have he := hp.periodic 0
  rw [zero_add] at he
  obtain ⟨r,hr,hz⟩ := exists_deriv_eq_zero two_pi_pos hp.diff.continuous.continuousOn he.symm
  rw [start,div_le_iff₀ hp.pos,mul_comm]
  rcases le_total r π with ha|ha
  · have h := hp.lip 0 r
    rw [hz,sub_zero,zero_sub,abs_neg,abs_of_pos hr.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ha hp.pos.le)
  · have h := hp.lip (0+2*π) r
    rw [periodic_deriv hp.periodic 0,hz,sub_zero,zero_add,
      abs_of_pos (sub_pos.mpr hr.2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hp.pos.le)

theorem join_Ioi (hab : a ≤ b) (hl : IntervalIntegrable f volume a b)
    (hr : IntegrableOn f (Ioi b)) :
    IntegrableOn f (Ioi a) ∧
      (∫ t in Ioi a, f t) = (∫ t in a..b, f t) + ∫ t in Ioi b, f t := by
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hx.2) hy)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hl
  rw [intervalIntegral.integral_of_le hab,← Ioc_union_Ioi_eq_Ioi hab]
  exact ⟨hl.union hr,setIntegral_union hd measurableSet_Ioi hl hr⟩

theorem ray (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f 0 = 0) :
    IntegrableOn (weight f) (Ioi (start f B)) ∧
    (∫ t in Ioi (start f B), weight f t) ≤
      (∫ t in (0:ℝ)..π, capped f B t) + 4*|deriv f 0| + mass f := by
  obtain ⟨hi,he⟩ := endpoint hf hp hz pi_pos (start_pi hp)
  obtain ⟨hj,hs⟩ := join_Ioi (start_pi hp) hi (weight_int hf pi_pos)
  exact ⟨hj,hs.le.trans (add_le_add he (tail hf))⟩

theorem signed_tail (f : ℝ → ℝ) (a : ℝ) :
    |∫ t in Ioi a, f t/t^2| ≤ ∫ t in Ioi a, weight f t := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext t
  simp only [norm_eq_abs,abs_div,abs_pow,sq_abs,weight]

end DeGregorio.Hardy

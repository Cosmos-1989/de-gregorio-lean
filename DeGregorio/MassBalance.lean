module
public import DeGregorio.PeriodicRay
public import DeGregorio.BandFormula

/-!
# Dissipation controls the two masses

Only the first of the two nonnegative terms is needed. Its outer
weight is the negative mass, whereas each incoming profile costs
the square of the positive mass.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory DeGregorio.Flux
open scoped ENNReal
namespace DeGregorio.Ray

theorem incoming_period {v : ℝ → ℝ} (hp : Function.Periodic v (2*π)) (y : ℝ) :
    mass (2*π) (fun b => max (v (y-b)) 0) = mass (2*π) (positivePart v) := by
  have hh : Function.Periodic (positivePart v) (2*π) :=
    fun x => congrArg (max · 0) (hp x)
  change (∫ b in (0 : ℝ)..2*π, positivePart v (y-b)) = _
  rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  simpa only [sub_add_cancel,zero_add,mass] using hh.intervalIntegral_add_eq (y-2*π) 0

theorem dissipates :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ → ℝ, Continuous v → Function.Periodic v (2*π) →
      ENNReal.ofReal (mass (2*π) (negativePart v) *
        (C * (mass (2*π) (positivePart v))^2)) ≤ dissipation v := by
  obtain ⟨C,hC,h⟩ := periodic_profile two_pi_pos
  refine ⟨C,hC,fun v hv hp => ?_⟩
  have hd (y : ℝ) :
      ENNReal.ofReal (C * mass (2*π) (positivePart v)^2) ≤ D (incoming v y) := by
    have hc : Continuous (fun b => max (v (y-b)) 0) := by fun_prop
    have hh : Function.Periodic (fun b => max (v (y-b)) 0) (2*π) := by
      intro b
      dsimp only
      rw [← sub_sub,hp.sub_eq]
    rw [← incoming_period hp y]
    exact h _ hc hh (fun _ => le_max_right _ _)
  have hn : Continuous (negativePart v) := hv.neg.max continuous_const
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
    (hn.intervalIntegrable (μ := volume) _ _)
  have hm : 0 ≤ mass (2*π) (negativePart v) :=
    intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => le_max_right _ _)
  rw [ENNReal.ofReal_mul hm, mass, intervalIntegral.integral_of_le two_pi_pos.le,
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
      (fun _ => le_max_right _ _)), ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (le_add_right le_rfl :
    (∫⁻ y in Ioc (0 : ℝ) (2*π), ENNReal.ofReal (max (-v y) 0) * D (incoming v y)) ≤
      dissipation v)
  exact lintegral_mono fun y => mul_le_mul_right (hd y) _

theorem sign_masses {v : ℝ → ℝ} (hv : Continuous v) :
    let m := mass (2*π) (positivePart v)
    let n := mass (2*π) (negativePart v)
    0 ≤ m ∧ 0 ≤ n ∧ m + n = (∫ x in (0 : ℝ)..2*π, |v x|) ∧
      m - n = ∫ x in (0 : ℝ)..2*π, v x := by
  have hp : Continuous (positivePart v) := hv.max continuous_const
  have hn : Continuous (negativePart v) := hv.neg.max continuous_const
  have hi := hp.intervalIntegrable (μ := volume) 0 (2*π)
  have hj := hn.intervalIntegrable (μ := volume) 0 (2*π)
  refine ⟨intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => le_max_right _ _),
    intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => le_max_right _ _), ?_, ?_⟩
  · rw [mass,mass, ← intervalIntegral.integral_add hi hj]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [positivePart,negativePart]
    rcases le_total (v x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
  · rw [mass,mass, ← intervalIntegral.integral_sub hi hj]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [positivePart,negativePart]
    rcases le_total (v x) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
    rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

end DeGregorio.Ray

module
public import DeGregorio.CappedMoment

/-! # From a physical principal value to simultaneous cutoffs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment
open Line Ray

variable {f : ℝ → ℝ} {x a s y : ℝ}

theorem cap_outside (ha : a ≤ 1) (hs : |x|+1 < s) :
    a < |s-x| ∧ capped a (0-s) = log (0-s) ∧ capped a (x-s) = log (x-s) := by
  have hp : a < |s-x| := by linarith [le_abs_self x,le_abs_self (s-x)]
  have hn : a < |0-s| := by linarith [abs_nonneg x,neg_le_abs (0-s)]
  refine ⟨hp,?_⟩
  rw [abs_sub_comm] at hp
  rw [capped,capped,max_eq_right hp.le,max_eq_right hn.le,log_abs,log_abs]
  exact ⟨rfl,rfl⟩

theorem decompose (f : ℝ → ℝ) (x : ℝ) (ha : a ≤ 1) (hs : 0 < s) :
    chopped f x a s =
      (puncture x a).indicator (fun z => raw f x z - localLog f log x z) s +
        localLog f (capped a) x s := by
  rw [chopped,localLog,localLog,pole, abs_sub_comm x s]
  rcases le_or_gt s (|x|+1) with h|h
  · have hm : s ∈ Ioc 0 (|x|+1) := ⟨hs,h⟩
    rw [indicator_of_mem hm]
    by_cases hl : a < |s-x|
    · rw [indicator_of_mem (show s ∈ puncture x a from ⟨hs,hl⟩),
        indicator_of_mem hm,raw,add_sub_cancel_right,ite_eq_left hl]
    rw [indicator_of_notMem (show s ∉ puncture x a from fun k => hl k.2),
      ite_eq_right hl,mul_zero,zero_div]
  have hm : s ∉ Ioc 0 (|x|+1) := fun k => h.not_ge k.2
  obtain ⟨hl,h₁,h₂⟩ := cap_outside ha h
  rw [indicator_of_mem (show s ∈ puncture x a from ⟨hs,hl⟩),
    indicator_of_notMem hm,indicator_of_notMem hm,raw,sub_zero,add_zero,ite_eq_left hl,
    logPiece,logPiece,h₁,h₂]

theorem chopped_limit (hf : Continuous f) (h : IsPV (raw f x) x y) :
    (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (chopped f x a) (Ioi 0)) ∧
    Tendsto (fun a => ∫ s in Ioi (0:ℝ), chopped f x a s) (𝓝[>] 0) (𝓝 y) := by
  have hg := h.sub (IsPV.regular (local_int hf x).integrableOn x)
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (chopped f x a) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), chopped f x a s) =
        (∫ s in puncture x a, raw f x s - localLog f log x s) +
        ∫ s in Ioi (0:ℝ), localLog f (capped a) x s := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hg.1] with a ha hi
    have hj := (integrable_indicator_iff (puncture_meas x a)).mpr hi
    have hk := capped_int hf ha.1 x
    have ht := (hj.add hk).integrableOn (s := Ioi (0:ℝ))
    have hu : EqOn (chopped f x a) _ (Ioi 0) := fun _ hs => decompose f x ha.2 hs
    refine ⟨ht.congr_fun hu.symm measurableSet_Ioi,?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hu,integral_add hj.integrableOn hk.integrableOn,
      setIntegral_indicator (puncture_meas x a),inter_eq_right.mpr (show puncture x a ⊆ Ioi 0
        from inter_subset_left)]
  have ht := hg.2.add (restore hf x)
  rw [sub_add_cancel] at ht
  exact ⟨he.mono fun _ ha => ha.1,ht.congr' (he.mono fun _ ha => ha.2.symm)⟩

end DeGregorio.Moment

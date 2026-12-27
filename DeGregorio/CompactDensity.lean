module
public import DeGregorio.ScaleFamily

/-!
# Compact profiles

It suffices to control the two masses up to the support radius.
No bound at all on the negative half of the real lift is used.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Scale

def Compact (f : ℝ → ℝ) (R B T : ℝ) : Prop :=
  Continuous f ∧ (∀ r, 0 < r → 0 ≤ f r) ∧ (∀ r, T < r → f r = 0) ∧
    (∃ P : ℝ, ∀ r, 0 ≤ r → |f r| ≤ P*r) ∧
    (∀ r ∈ Ioc 0 T, mass f r ≤ min (R*r^2) (B*r*√r))

variable {f : ℝ → ℝ} {R B T : ℝ}

theorem mass_stop (hf : Continuous f) (hc : ∀ t, T < t → f t = 0) {r : ℝ} (hr : T ≤ r) :
    mass f r = mass f T := by
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 T) (hf.intervalIntegrable T r)
  have hz : (∫ t in T..r, f t) = 0 := by
    rw [intervalIntegral.integral_of_le hr]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hc t ht.1
  rw [hz,add_zero] at he
  exact he.symm

theorem Compact.bounds (h : Compact f R B T) (ht : 0 < T) : Density f R B := by
  obtain ⟨hf,hp,hc,hl,hm⟩ := h
  obtain ⟨ha,hb⟩ := le_min_iff.mp (hm T (right_mem_Ioc.mpr ht))
  have h0 : 0 ≤ mass f T := by
    rw [mass,intervalIntegral.integral_of_le ht.le]
    exact setIntegral_nonneg measurableSet_Ioc fun x hx => hp x hx.1
  have hr : 0 ≤ R := nonneg_of_mul_nonneg_left (h0.trans ha) (by positivity)
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (h0.trans hb) (by positivity)) ht
  have he (r : ℝ) (hu : 0 < r) : mass f r ≤ R*r^2 ∧ mass f r ≤ B*r*√r := by
    rcases le_total r T with hi|hi
    · exact le_min_iff.mp (hm r ⟨hu,hi⟩)
    rw [mass_stop hf hc hi]
    exact ⟨ha.trans (by gcongr),hb.trans (by gcongr)⟩
  exact ⟨hf,hp,hl,fun r hu => (he r hu).1,fun r hu => (he r hu).2⟩

theorem Compact.profile (h : Compact f R B T) (ht : 0 < T) : Ray.Admissible (3/2) f := by
  obtain ⟨hf,_,hc,⟨P,hp⟩,_⟩ := h
  have hP : 0 ≤ P := by simpa using (abs_nonneg _).trans (hp 1 zero_le_one)
  let M := P*(1+T)
  have hM : 0 ≤ M := by unfold M; positivity
  apply Ray.admissible_of_bounds (a := 0) (M := M) hf (by norm_num : (-1/2:ℝ) < 0)
  · intro t _
    have he (x : ℝ) (hx : x ∈ Icc 0 (exp t)) : |f x| ≤ M * exp t := by
      refine (hp x hx.1).trans (mul_le_mul ?_ hx.2 hx.1 hM)
      exact le_mul_of_one_le_right hP (by linarith)
    have hi := Ray.profile_bound (α := 3/2) he
    rwa [mul_assoc,← exp_add,show t+(1-3/2)*t = (1/2)*t by ring] at hi
  intro t _
  have he (x : ℝ) (hx : x ∈ Icc 0 (exp t)) : |f x| ≤ M := by
    rcases le_or_gt x T with hi|hi
    · exact (hp x hx.1).trans (mul_le_mul_of_nonneg_left (by linarith) hP)
    rwa [hc x hi,abs_zero]
  simpa only [show (1:ℝ)-3/2 = -1/2 by norm_num] using Ray.profile_bound (α := 3/2) he

end DeGregorio.Scale

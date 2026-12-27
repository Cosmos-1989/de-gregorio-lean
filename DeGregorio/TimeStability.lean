module
public import DeGregorio.EnergyRate
public import DeGregorio.Evolution

/-!
# A two-sided energy argument

Use opposite integrating factors on the two sides of the initial time.
The uniform coefficient bound is taken over a compact rectangle only.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Energy

theorem zero_initial {E : ℝ → ℝ} {T C : ℝ} (h₀ : E 0 = 0) (hn : ∀ t, 0 ≤ E t)
    (hd : ∀ t ∈ uIcc 0 T, ∃ d, HasDerivAt E d t ∧ |d| ≤ C * E t) :
    E T = 0 := by
  have he (t : ℝ) (ht : t ∈ uIcc 0 T) (k : ℝ) :
      ∃ d, |d| ≤ C * E t ∧ HasDerivAt (fun s => exp (k * s) * E s)
        (exp (k * t) * (d + k * E t)) t := by
    obtain ⟨d,h₁,h₂⟩ := hd t ht
    refine ⟨d,h₂,?_⟩
    convert ((hasDerivAt_id' t).const_mul k).exp.fun_mul h₁ using 1
    ring
  apply le_antisymm _ (hn T)
  rcases le_total 0 T with ht|ht
  · have hl := integral_le_boundary ht (f := fun _ => 0)
      (g := fun s => -(exp (-C * s) * E s)) continuousOn_const (fun t hm => by
        obtain ⟨d,h₁,h₂⟩ := he t (by rwa [uIcc_of_le ht])
          (-C)
        exact ⟨_, h₂.fun_neg, neg_nonneg.mpr
          (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [le_trans (le_abs_self _) h₁]))⟩)
    rw [intervalIntegral.integral_zero, h₀, mul_zero] at hl
    exact nonpos_of_mul_nonpos_right (by linarith only [hl] : exp (-C * T) * E T ≤ 0) (exp_pos _)
  · have hr := integral_le_boundary ht (f := fun _ => 0)
      (g := fun s => exp (C * s) * E s) continuousOn_const (fun t hm => by
        obtain ⟨d,h₁,h₂⟩ := he t (by rwa [uIcc_of_ge ht]) C
        exact ⟨_, h₂, mul_nonneg (exp_pos _).le (by linarith [(abs_le.mp h₁).1])⟩)
    rw [intervalIntegral.integral_zero, h₀, mul_zero] at hr
    exact nonpos_of_mul_nonpos_right (by linarith only [hr] : exp (C * T) * E T ≤ 0) (exp_pos _)

theorem rectangle_bound {f : Field} (hf : Smooth f) (T : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc (-|T|) |T|, ∀ x ∈ Icc 0 (2 * π), |f t x| ≤ M := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := -|T|) (b := |T|)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
      (ContDiff.continuous hf).continuousOn
  exact ⟨M, fun t ht x hx => (Real.norm_eq_abs _).symm.le.trans (hM (t,x) ⟨ht,hx⟩)⟩

def diff (w v : Field) : Field := fun t x => w t x - v t x

theorem space_diff {w v : Field} (hw : Smooth w) (hv : Smooth v) (t x : ℝ) :
    deriv (diff w v t) x = dx w t x - dx v t x :=
  ((hw.space_deriv t x).fun_sub (hv.space_deriv t x)).deriv

theorem time_diff {w v : Field} (hw : Smooth w) (hv : Smooth v) (t x : ℝ) :
    dt (diff w v) t x = dt w t x - dt v t x :=
  ((hw.time_deriv t x).fun_sub (hv.time_deriv t x)).deriv

variable {w v u r : Field} {t : ℝ} (h : EvolvesAt w u t) (h' : EvolvesAt v r t)
include h h'

theorem diff_hilbert : Hilbert (diff w v t) (deriv (diff u r t)) := by
  rw [show deriv (diff u r t) = fun x => dx u t x - dx r t x from
    funext (space_diff h.hu h'.hu t)]
  exact h.hilbert.sub h'.hilbert h.w_data.1.continuous h.u_data.derivative.1.continuous
    h'.w_data.1.continuous h'.u_data.derivative.1.continuous

theorem diff_normalized (hu : (∫ x in (0 : ℝ)..(2 * π), u t x) = 0)
    (hr : (∫ x in (0 : ℝ)..(2 * π), r t x) = 0) :
    (∫ x in (0 : ℝ)..(2 * π), diff u r t x) = 0 := by
  unfold diff
  rw [intervalIntegral.integral_sub ((h.hu.space t).continuous.intervalIntegrable _ _)
    ((h'.hu.space t).continuous.intervalIntegrable _ _), hu, hr, sub_self]

theorem diff_equation (x : ℝ) :
    dt (diff w v) t x + u t x * deriv (diff w v t) x =
    deriv (u t) x * diff w v t x + deriv (diff u r t) x * v t x -
      diff u r t x * deriv (v t) x := by
  rw [time_diff h.hw h'.hw, space_diff h.hw h'.hw, space_diff h.hu h'.hu]
  have he := h.equation x
  have he' := h'.equation x
  simp only [material, dx, diff] at he he' ⊢
  linear_combination he - he'

theorem difference_rate {M : ℝ}
    (hu : (∫ x in (0 : ℝ)..(2 * π), u t x) = 0)
    (hr : (∫ x in (0 : ℝ)..(2 * π), r t x) = 0)
    (hq : ∀ x ∈ Icc 0 (2 * π), |dx u t x| ≤ M)
    (hv : ∀ x ∈ Icc 0 (2 * π), |v t x| ≤ M)
    (hx : ∀ x ∈ Icc 0 (2 * π), |dx v t x| ≤ M) :
    ∃ d, HasDerivAt (fun s => mass (diff w v s)) d t ∧
      |d| ≤ 7 * M * mass (diff w v t) := by
  have hs : Smooth (diff w v) := h.hw.minus h'.hw
  exact ⟨_, mass_deriv hs t,
    stability (v := v t) h.u_data (h.u_data.sub h'.u_data) (h.w_data.sub h'.w_data)
      (hs.time_smooth.space t).continuous (diff_hilbert h h') (diff_normalized h h' hu hr)
      (diff_equation h h') hq hv hx⟩

end DeGregorio.Energy

module
public import DeGregorio.BoundaryFlux

/-!
# The affine cancellation in the strain bracket

Only half-Hölder control at scales up to one is needed. The estimate
below also covers a bounded Lipschitz strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Flux

def bracket (Q : ℝ → ℝ) (x r : ℝ) :=
  Q x + Q (x+r) - 2/r * ∫ b in x..x+r, Q b

structure Half (Q : ℝ → ℝ) (P : ℝ) : Prop where
  cont : Continuous Q
  nonneg : 0 ≤ P
  bound : ∀ x, |Q x| ≤ P
  modulus : ∀ x y, |x-y| ≤ 1 → |Q x - Q y| ≤ P * √|x-y|

theorem Test.half {Q : ℝ → ℝ} {P : ℝ} (h : Test Q P) : Half Q P := by
  refine ⟨h.cont,h.nonneg,h.bound,fun x y hxy =>
    (h.lip x y).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)⟩
  exact Real.le_sqrt_self_iff.mpr hxy

theorem integral_joints {X : Type*} [TopologicalSpace X] {F : X → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous (fun z => ∫ x in a z..b z, F z x) := by
  have he (z : X) : (∫ x in a z..b z, F z x) =
      (∫ x in (0 : ℝ)..b z, F z x) - ∫ x in (0 : ℝ)..a z, F z x := by
    have hc : Continuous (F z) := hF.comp (continuous_const.prodMk continuous_id)
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))
  simp_rw [he]
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hb).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF ha)

theorem bracket_cont {Q : ℝ → ℝ} (hc : Continuous Q) (r : ℝ) :
    Continuous (fun x => bracket Q x r) :=
  (hc.add (hc.comp (continuous_id.add continuous_const))).sub
    ((integral_joints (F := fun _ : ℝ => Q) (hc.comp continuous_snd)
      continuous_id (continuous_id.add continuous_const)).const_mul _)

theorem bracket_meas {Q : ℝ → ℝ} (hc : Continuous Q) :
    Measurable (Function.uncurry (bracket Q)) := by
  have hi := integral_joints (F := fun _ : ℝ × ℝ => Q) (hc.comp continuous_snd)
    continuous_fst (continuous_fst.add continuous_snd)
  exact ((hc.comp continuous_fst).add (hc.comp (continuous_fst.add
    continuous_snd))).measurable.sub
    ((measurable_const.div measurable_snd).mul hi.measurable)

theorem bracket_estimate {Q : ℝ → ℝ} (hc : Continuous Q) {x r P : ℝ} (hr : 0 < r)
    (h : ∀ b ∈ Icc x (x+r), |Q x - Q b| ≤ P ∧ |Q (x+r) - Q b| ≤ P) :
    |bracket Q x r| ≤ 2*P := by
  have hi := hc.intervalIntegrable (μ := volume) x (x+r)
  let F := fun b => (Q x + Q (x+r)) - 2 * Q b
  have he : bracket Q x r = (∫ b in x..x+r, F b) / r := by
    unfold F bracket
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      add_sub_cancel_left]
    field_simp
  rw [he, abs_div, abs_of_pos hr, div_le_iff₀ hr, ← norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*P) ?_).trans_eq
    (by rw [add_sub_cancel_left, abs_of_pos hr])
  rw [uIoc_of_le (le_add_of_nonneg_right hr.le)]
  intro b hb
  obtain ⟨h1,h2⟩ := h b (Ioc_subset_Icc_self hb)
  rw [norm_eq_abs, show F b = (Q x-Q b) + (Q (x+r)-Q b) by unfold F; ring, two_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

namespace Half
variable {Q : ℝ → ℝ} {P : ℝ} (h : Half Q P)
include h

theorem small (x : ℝ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    |bracket Q x r| ≤ 2 * (P * √r) := by
  refine bracket_estimate h.cont hr.1 (fun b hb => ?_)
  have bound (y : ℝ) (hy : |y-b| ≤ r) : |Q y - Q b| ≤ P * √r :=
    (h.modulus y b (hy.trans hr.2)).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hy) h.nonneg)
  have hr' := hr.1
  have hb1 := hb.1
  have hb2 := hb.2
  exact ⟨bound _ (abs_le.mpr ⟨by linarith,by linarith⟩),
    bound _ (abs_le.mpr ⟨by linarith,by linarith⟩)⟩

theorem large (x : ℝ) {r : ℝ} (hr : 0 < r) : |bracket Q x r| ≤ 2 * (P+P) := by
  have bound (x y : ℝ) := (abs_sub _ _).trans (add_le_add (h.bound x) (h.bound y))
  exact bracket_estimate h.cont hr (fun b _ => ⟨bound x b,bound (x+r) b⟩)

end Half
end DeGregorio.Flux

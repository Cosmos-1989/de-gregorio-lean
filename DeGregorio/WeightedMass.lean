module
public import DeGregorio.RadialMass
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Weighted masses from the two primitive estimates

Adding a scalar function to the average gives an upper primitive
for f(t)/t. The two choices are Rt and 2B√t. A third comparison,
away from zero, accounts for the logarithm in the sum over scales.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Scale.Density

variable {f : ℝ → ℝ} {R B : ℝ} (h : Density f R B)
include h

theorem quotient_comparison {b : ℝ} (hb : 0 ≤ b) (q : ℝ → ℝ)
    (hc : ContinuousOn q (Icc 0 b)) (hz : q 0 = 0)
    (hd : ∀ x, 0 < x → ∃ d, HasDerivAt q d x ∧ mass f x / x^2 ≤ d) :
    (∫ t in (0:ℝ)..b, f t / t) ≤ avg f b + q b := by
  let F (x : ℝ) := avg f x + q x
  have he (x : ℝ) (hx : x ∈ Ioo 0 b) : HasDerivAt F (deriv F x) x ∧ f x / x ≤ deriv F x := by
    obtain ⟨d,hd',hl⟩ := hd x hx.1
    have hf : HasDerivAt F _ x := (h.avg_deriv hx.1).fun_add hd'
    rw [hf.deriv]
    exact ⟨hf,by linarith only [hl]⟩
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb
    (show ContinuousOn F (Icc 0 b) from (h.avg_cont b).add hc)
    (fun x hx => (he x hx).1.hasDerivWithinAt) (h.quotient_int b) (fun x hx => (he x hx).2)
  simpa [F,hz,avg] using hi

theorem quotient_first {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, f t / t) ≤ 2*R*b := by
  have he := h.quotient_comparison hb (fun t => R*t) (by fun_prop) (by simp)
    (fun x hx => ⟨_,(hasDerivAt_id' x).const_mul R, by
      rw [mul_one,div_le_iff₀ (by positivity)]
      exact h.first x hx⟩)
  linarith only [he,h.avg_first hb]

theorem quotient_second {b : ℝ} (hb : 0 < b) :
    (∫ t in (0:ℝ)..b, f t / t) ≤ 3*B*√b := by
  have he := h.quotient_comparison hb.le (fun t => 2*B*√t) (by fun_prop) (by simp)
    (fun x hx => ⟨_,(hasDerivAt_sqrt hx.ne').const_mul (2*B), by
      have hs := sqrt_pos.mpr hx
      refine (div_le_div_of_nonneg_right (h.second x hx) (sq_nonneg _)).trans_eq ?_
      field_simp
      rw [sq_sqrt hx.le]⟩)
  linarith only [he,h.avg_second hb]

theorem weighted_deriv {t : ℝ} (ht : 0 < t) :
    ∃ d, HasDerivAt (fun x => avg f x / √x + (3*B/2) * log x) d t ∧
      f t / (t*√t) ≤ d := by
  have hs := sqrt_pos.mpr ht
  refine ⟨_,((h.avg_deriv ht).fun_div (hasDerivAt_sqrt ht.ne') hs.ne').fun_add
    ((hasDerivAt_log ht.ne').const_mul (3*B/2)),?_⟩
  dsimp only [avg]
  field_simp
  rw [sq_sqrt ht.le]
  rw [pow_succ (√t) 2,sq_sqrt ht.le]
  linear_combination (3*t) * h.second t ht

theorem weighted_tail {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, f t / (t*√t)) ≤ B + 3*B/2 * log (b/a) := by
  have hb := ha.trans_le hab
  have hc : ContinuousOn (fun t => f t / (t*√t)) (Icc a b) :=
    h.cont.continuousOn.div (by fun_prop) (fun t ht => by
      have hpos := ha.trans_le ht.1
      positivity)
  have hi := integral_le_boundary hab hc (g := fun x => avg f x / √x + (3*B/2) * log x)
    (fun t ht => h.weighted_deriv (ha.trans_le ht.1))
  rw [log_div hb.ne' ha.ne']
  have hu := (div_le_iff₀ (sqrt_pos.mpr hb)).mpr (h.avg_second hb)
  have hl : 0 ≤ avg f a / √a :=
    div_nonneg (div_nonneg (h.mass_nonneg ha.le) ha.le) (sqrt_nonneg _)
  linarith only [hi,hu,hl]

end DeGregorio.Scale.Density

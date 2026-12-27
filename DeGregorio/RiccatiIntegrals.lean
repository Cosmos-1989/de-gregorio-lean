module
public import DeGregorio.StrainTime

/-! # Three integrated pressure bounds from the Riccati equation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

def first (Q P : ℝ → ℝ) (s : ℝ) := (1 + P s) / Q s
def second (Q P : ℝ → ℝ) (s : ℝ) := (1 + P s) / (Q s)^2
def overhead (m : ℝ) := 2+m^2

theorem integral_price {a b : ℝ} (hab : a ≤ b) {f g c : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hc : ContinuousOn c (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ d, HasDerivAt g d x ∧ f x ≤ d + c x) :
    (∫ x in a..b, f x) ≤ g b - g a + ∫ x in a..b, c x := by
  have hu := integral_le_boundary hab (g:=g) (hf.sub hc) (fun _ hx => by
    obtain ⟨d,hd,he⟩ := h _ hx
    exact ⟨d,hd,sub_le_iff_le_add.mpr he⟩)
  simp only [Pi.sub_apply,intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc hab)
    (hc.intervalIntegrable_of_Icc hab)] at hu
  exact sub_le_iff_le_add.mp hu

theorem overhead_pos (m : ℝ) : 0 < overhead m := by unfold overhead; positivity

namespace Curve
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem first_cont : ContinuousOn (first Q P) (Icc 0 T) :=
  (continuousOn_const.add h.cont).div h.continuous (fun _ hx => (h.positive _ hx).ne')

theorem second_cont : ContinuousOn (second Q P) (Icc 0 T) :=
  (continuousOn_const.add h.cont).div (h.continuous.pow 2)
    (fun _ hx => pow_ne_zero _ (h.positive _ hx).ne')

theorem pressure :
    (∫ t in (0:ℝ)..T, 1 + P t) ≤ Q 0 + overhead m*T + ∫ t in (0:ℝ)..T, Q t^2 := by
  have he := integral_price h.time (g:=fun t => -Q t)
    (f:=fun t => 1+P t) (c:=fun t => overhead m+Q t^2)
    (continuousOn_const.add h.cont) (continuousOn_const.add (h.continuous.pow 2))
    (fun t ht => ⟨_,(h.law t ht).fun_neg,by dsimp only [overhead]; nlinarith [sq_nonneg m]⟩)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (show IntervalIntegrable (fun t => Q t^2) volume 0 T from
      (h.continuous.pow 2).intervalIntegrable_of_Icc h.time),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he
  linarith only [he,h.positive _ (right_mem_Icc.mpr h.time)]

theorem first_integral :
    (∫ t in (0:ℝ)..T, first Q P t) ≤ log (Q 0) + overhead m*T + ∫ t in (0:ℝ)..T, Q t := by
  have he := integral_price h.time (g:=fun t => -log (Q t)) (c:=fun t => overhead m+Q t)
    h.first_cont (continuousOn_const.add h.continuous) (fun t ht => by
      have hp := h.positive t ht
      refine ⟨_,((h.law t ht).log hp.ne').fun_neg,?_⟩
      dsimp only [first,overhead]
      field_simp
      nlinarith [h.active t ht,mul_le_mul_of_nonneg_left (h.active t ht) (sq_nonneg m)])
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (h.continuous.intervalIntegrable_of_Icc h.time),
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he
  linarith only [he,log_nonneg (h.active _ (right_mem_Icc.mpr h.time))]

theorem second_integral :
    (∫ t in (0:ℝ)..T, second Q P t) ≤ 1 + overhead m*T := by
  have he := integral_price h.time (g:=fun t => (Q t)⁻¹) (c:=fun _ => overhead m)
    h.second_cont continuousOn_const (fun t ht => by
      have hp := h.positive t ht
      refine ⟨_,h.inv_law ht,?_⟩
      dsimp only [second,overhead]
      field_simp
      have hb : 1 ≤ Q t^2 := one_le_pow₀ (h.active t ht)
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg m)])
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he
  linarith only [he,(h.inv_range (right_mem_Icc.mpr h.time)).2,
    (h.inv_range (left_mem_Icc.mpr h.time)).1]

end Curve
end DeGregorio.StrainTime

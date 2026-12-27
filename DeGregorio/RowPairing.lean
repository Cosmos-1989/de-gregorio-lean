module
public import DeGregorio.RegularRows

/-!
# Pairing a principal value with the density

Fubini is used only after subtracting from the numerator at the
pole. The odd term then pairs with a difference of correlations.
Reflection removes it and restores the symmetric logarithmic kernel.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Ray

def col (X H : ℝ → ℝ) (h : ℝ) := ∫ t, X t * row X H t h

theorem col_eval {X : ℝ → ℝ} (x : Decay X) (H : ℝ → ℝ) (h : ℝ) :
    col X H h = corr X X h * (H h + primitive h) - corr X X 0 * primitive h := by
  have he : (fun t => X t * row X H t h) =
      fun t => X t * X (t+h) * (H h + primitive h) - X t * X (t+0) * primitive h := by
    funext t
    rw [row,add_zero]
    ring
  rw [col,he,integral_sub ((x.cross_integrable x h).mul_const _)
    ((x.cross_integrable x 0).mul_const _),integral_mul_const,integral_mul_const]
  rfl

theorem matched {X H : ℝ → ℝ} (x : Decay X) (hl : RowControl X) (hm : Measurable H)
    (hi : Integrable H) :
    Integrable (fun t => X t * response X H t) ∧
      2 * (∫ t, X t * response X H t) = ∫ h, (H h + H (-h)) * corr X X h := by
  have hp := rows_int x hl hm hi
  have hi' := hp.integral_prod_left
  have he := integral_integral_swap hp
  simp only [Function.uncurry_apply_pair,integral_const_mul] at hi' he
  have hj : Integrable (col X H) := hp.integral_prod_right
  have hh : (∫ t, X t * response X H t) = ∫ h, col X H h := he
  refine ⟨hi',?_⟩
  rw [hh,two_mul]
  nth_rw 2 [← integral_neg_eq_self (col X H) volume]
  rw [← integral_add hj hj.comp_neg]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [col_eval x,primitive_odd,corr_symm]
  ring

def directed (m : ℕ) (P : ℝ → ℝ) (h : ℝ) := (m:ℝ) * oriented m P h

namespace Correction
variable {m : ℕ} {P n : ℝ → ℝ} (c : Correction m P)
include c

theorem directed_int : Integrable (directed m P) := c.oriented_int.const_mul _
theorem directed_meas : Measurable (directed m P) := measurable_const.mul c.oriented_meas

theorem paired (h : Admissible (index m) n) (hl : RowControl (transformed (index m) n)) :
    let X := transformed (index m) n
    Integrable (fun t => X t * response X (directed m P) t) ∧
      2 * (∫ t, X t * response X (directed m P) t) =
        -(m:ℝ) * (D (profile (index m) n)).toReal := by
  obtain ⟨hi,he⟩ := matched h.value hl c.directed_meas c.directed_int
  have hs (a : ℝ) : directed m P a + directed m P (-a) = combined m P 1 a := by
    rw [directed,directed,combined,combo,one_mul,mul_add]
  simp only [hs] at he
  have hc := convolution_integral h.value (measurable_const.mul (c.combo_meas 1))
    (even_integral (combined_even m P) c.system.int).1
  exact ⟨hi,he.trans (hc.2.symm.trans (c.corrected h).2)⟩

end Correction
end DeGregorio.Ray

module
public import DeGregorio.EndpointNorm

/-!
# Paying for the cap with a logarithm of the Sobolev norm

The coefficient of the logarithm only uses the endpoint entropy
and a bound for the slopes at roots. In a transported family both
quantities can be set from the initial data.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

theorem entropy_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ entropy s :=
  mul_nonneg hs (by positivity)

theorem charges_nonneg (f : ℝ → ℝ) (c : ℝ) : 0 ≤ chargeSum f c :=
  tsum_nonneg (fun _ => add_nonneg
    (entropy_nonneg (abs_nonneg _)) (entropy_nonneg (abs_nonneg _)))

theorem log_norm3 {K₀ : ℝ} (hk : exp 1 ≤ K₀) (f : ℝ → ℝ) :
    1 ≤ log (K₀ + norm3 f) := by
  have h := log_le_log (exp_pos 1)
    (hk.trans (le_add_of_nonneg_right (norm3_nonneg f)))
  rwa [log_exp] at h

theorem log_payment {K₀ : ℝ} (hk : exp 1 ≤ K₀) (f : ℝ → ℝ) :
    1+|log (8*curvature f)| ≤ 25*log (K₀ + norm3 f) := by
  have h₀ : 1 ≤ K₀ := (one_le_exp zero_le_one).trans hk
  have h₁ := log_norm3 hk f
  have h₂ : 1 ≤ 8*curvature f := by linarith [curvature_ge f]
  have hv : 0 < K₀ + norm3 f := by linarith [norm3_nonneg f]
  have he : 8*curvature f ≤ 24*(K₀ + norm3 f) := by unfold curvature; linarith
  have hl := log_le_log (zero_lt_one.trans_le h₂) he
  rw [log_mul (by norm_num) hv.ne'] at hl
  rw [abs_of_nonneg (log_nonneg h₂)]
  linarith only [h₁,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 24)]

theorem level_lower {f : ℝ → ℝ} {c K₀ K₁ S : ℝ} (hk : exp 1 ≤ K₀) (hs : 0 ≤ S)
    (hc : coefficient f c S ≤ K₁) :
    1 + mass f + log (K₀ + norm3 f) + (budget f (curvature f) c + 4*S) ≤ level f c K₀ K₁ := by
  have hl := log_norm3 hk f
  have he := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hl)
  unfold coefficient at he
  unfold budget level
  linarith only [he,mul_le_mul_of_nonneg_left hl hs,
    mul_le_mul_of_nonneg_right (log_payment hk f) (charges_nonneg f c)]

theorem mass_ge (f : ℝ → ℝ) : 1 ≤ mass f :=
  le_add_of_nonneg_right (intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => abs_nonneg _))

structure LevelBounds (f : ℝ → ℝ) (c S K₀ K₁ : ℝ) : Prop where
  data : Control f (curvature f) c S
  base : exp 1 ≤ K₀
  factor : coefficient f c S ≤ K₁

namespace LevelBounds
variable {f : ℝ → ℝ} {c S K₀ K₁ : ℝ} (h : LevelBounds f c S K₀ K₁)
include h

theorem lower :
    1+mass f+log (K₀+norm3 f)+(budget f (curvature f) c+4*S) ≤ level f c K₀ K₁ :=
  level_lower h.base h.data.S_nonneg h.factor

theorem mass_log : mass f + log (K₀+norm3 f) ≤ level f c K₀ K₁ := by
  linarith only [h.lower,h.data.nonneg,h.data.S_nonneg]

theorem one : 1 ≤ level f c K₀ K₁ :=
  (mass_ge f).trans ((le_add_of_nonneg_right (zero_le_one.trans (log_norm3 h.base f))).trans
    h.mass_log)

theorem funds : 1 + budget f (curvature f) c + 4*S ≤ level f c K₀ K₁ := by
  linarith only [h.lower,mass_ge f,log_norm3 h.base f]

theorem available : budget f (curvature f) c + 4*S ≤ level f c K₀ K₁ :=
  (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans (by
    rw [← add_assoc]; exact h.funds)

end LevelBounds
end DeGregorio.Fisher

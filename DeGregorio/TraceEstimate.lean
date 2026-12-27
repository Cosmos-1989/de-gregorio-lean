module
public import DeGregorio.TraceFormula
public import DeGregorio.TraceLog

/-!
# The pressure controls every interval average of the trace

Cauchy–Schwarz is applied to a finite set of frequency cells.
The pressure accounts for one factor exactly. The other factor
is uniform in the truncation and the location of the interval.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology Finset
namespace DeGregorio.Trace
open Pressure

variable {u : ℝ → ℝ} {ℓ : ℝ}

def truncation (u : ℝ → ℝ) (x a ℓ : ℝ) (m : ℕ) :=
  ∑ k ∈ range m, tail u x k * modeIntegral a ℓ k

theorem partial_cost (hu : SmoothDatum u) (x a : ℝ) (hl : 0 < ℓ) (m : ℕ) :
    ‖truncation u x a ℓ m‖^2 ≤ (P u x/2)*price ℓ := by
  let w := fun k : ℕ => √(2*(k:ℝ)+1)
  let F := fun k => w k * ‖tail u x k‖
  let G := fun k => ‖modeIntegral a ℓ k‖ / w k
  have hw (k) : 0 < w k := by unfold w; positivity
  have hF : ∑ k ∈ range m, F k ^ 2 ≤ P u x / 2 := by
    have he := pressure_sum hu x
    have hh := (he.summable.sum_le_tsum (range m) (fun k _ => by positivity)).trans_eq he.tsum_eq
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),sum_mul]
    refine le_trans (sum_le_sum fun k _ => ?_) hh
    dsimp only [F,w]
    rw [mul_pow,sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have hG : ∑ k ∈ range m, G k ^ 2 ≤ price ℓ := by
    refine le_trans (sum_le_sum fun k _ => ?_) (total_expense hl a m)
    dsimp only [G,w,expense]
    rw [div_pow,sq_sqrt (by positivity)]
  have hfg : ‖truncation u x a ℓ m‖ ≤ ∑ k ∈ range m, F k * G k := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    dsimp only [F,G]
    rw [norm_mul]
    have hk := hw k
    exact le_of_eq (by field_simp)
  exact (pow_le_pow_left₀ (norm_nonneg _) hfg 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ F G).trans
      (mul_le_mul hF hG (by positivity) ((by positivity : 0 ≤ ∑ k ∈ range m, F k^2).trans hF)))

theorem partial_limit (hu : SmoothDatum u) (x a : ℝ) (hl : 0 < ℓ) :
    Tendsto (fun m => (2*Complex.I)*truncation u x a ℓ m) atTop
      (𝓝 (∫ t in a..a+ℓ, L u x t)) := by
  have hs := integrate_series (F := fun k t => tail u x k * cell k t)
    (show a ≤ a+ℓ by linarith) (tails hu x)
    (fun k => continuous_const.mul (cell_cont k))
    (fun k t => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cell_norm _ _))
  simp only [intervalIntegral.integral_const_mul] at hs
  simp only [L,intervalIntegral.integral_const_mul]
  exact hs.tendsto_sum_nat.const_mul _

theorem trace_average (hu : SmoothDatum u) (x a : ℝ) (hl : 0 < ℓ) :
    ‖∫ t in a..a+ℓ, L u x t‖^2 ≤ 2*P u x*price ℓ := by
  refine le_of_tendsto ((partial_limit hu x a hl).norm.pow 2)
    (Eventually.of_forall fun m => ?_)
  rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,mul_pow]
  linarith only [partial_cost hu x a hl m]

end DeGregorio.Trace

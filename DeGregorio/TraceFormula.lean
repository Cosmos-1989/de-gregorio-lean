module
public import DeGregorio.TraceSum

/-!
# Difference quotients and the analytic trace at a point

The series defines the trace even at zero. No division by a
displacement occurs in the representation by averaged derivatives.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Trace

def L (u : ℝ → ℝ) (x t : ℝ) := (2*Complex.I) * ∑' k, tail u x k * cell k t

variable {u w : ℝ → ℝ}

theorem trace_cont (hu : SmoothDatum u) (x : ℝ) : Continuous (L u x) := by
  apply continuous_const.mul
  exact continuous_tsum (fun k => continuous_const.mul (cell_cont k))
    (tails hu x) (fun k t => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cell_norm _ _))

theorem trace_series (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (x t : ℝ) : L u x t = ∫ v in (0:ℝ)..1, jet u w (x+t*v) := by
  let F (n : ℕ) (v : ℝ) := (n:ℂ) * coeffAt u x n * Fourier.basis n (t*v)
  have hs := integrate_series (F := F) (by norm_num : (0:ℝ) ≤ 1)
    (weighted hu) (fun n => continuous_const.mul
      ((Fourier.basis_continuous _).comp (continuous_const.mul continuous_id)))
    (fun n v => by unfold F; rw [norm_mul,Fourier.basis_norm,mul_one,norm_mul,
      Complex.norm_natCast,mode_norm])
  have he (v : ℝ) : jet u w (x+t*v) = (2*Complex.I)* ∑' n, F n v := by
    rw [jet_series hu hw hh]
    simp only [F,mode_shift,mul_assoc]
  simp_rw [L,cell_exchange hu,he]
  rw [intervalIntegral.integral_const_mul,← hs.tsum_eq]
  simp only [F,intervalIntegral.integral_const_mul]

theorem trace_origin (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (x : ℝ) : L u x 0 = jet u w x := by
  rw [trace_series hu hw hh]
  simp

theorem trace_diff (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (x t : ℝ) :
    (t:ℂ)*L u x t = ((u (x+t)-u x:ℝ):ℂ) +
      ((((coeff w 0).re*t - ∫ v in (0:ℝ)..t, w (x+v)):ℝ):ℂ) * Complex.I := by
  rw [trace_series hu hw hh,← Complex.real_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun v => jet u w (x+v)),
    mul_zero,mul_one]
  have cd := (contDiff_infty_iff_deriv.mp hu.1).2.continuous
  have hd : Continuous (fun v => deriv u (x+v)) := cd.comp (continuous_const.add continuous_id)
  have hc : Continuous (fun v => (coeff w 0).re-w (x+v)) :=
    continuous_const.sub (hw.1.continuous.comp (continuous_const.add continuous_id))
  have he : (∫ v in (0:ℝ)..t, deriv u (x+v)) = u (x+t) - u x := by
    rw [intervalIntegral.integral_comp_add_left (deriv u),add_zero]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ => ((contDiff_infty_iff_deriv.mp hu.1).1 z).hasDerivAt) (cd.intervalIntegrable _ _)
  have hwc : Continuous (fun v => w (x+v)) := hw.1.continuous.comp (continuous_const.add continuous_id)
  unfold jet
  rw [intervalIntegral.integral_add (hd.ofReal.intervalIntegrable _ _)
    ((hc.ofReal.mul continuous_const).intervalIntegrable _ _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,he,
    intervalIntegral.integral_sub intervalIntegrable_const
      (hwc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t]

theorem trace_im (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (x t : ℝ) :
    t*(L u x t).im = (coeff w 0).re*t - ∫ v in (0:ℝ)..t, w (x+v) := by
  simpa using congrArg Complex.im (trace_diff hu hw hh x t)

end DeGregorio.Trace

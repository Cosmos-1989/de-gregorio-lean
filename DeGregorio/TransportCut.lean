module
public import DeGregorio.FisherSchwarzian

/-! # Change of variables on a truncated material arc -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.RegularFlow
open Fisher Flow

variable {w u X : Field} {T l r x y : ℝ} (h : RegularFlow w u X T)
include h

theorem substitute (g : ℝ → ℝ) (x y : ℝ) :
    (∫ v in x..y, g (X T v) * dx X T v) = ∫ s in X T x..X T y, g s :=
  intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (h.final.smooth.space T).continuous.continuousOn
    (fun t _ => h.final.smooth.space_deriv T t) (fun t _ => (h.jac_pos t).le)

theorem pull_int (a : SignArc (w 0) l r) (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    IntervalIntegrable (pull w X T) volume x y := by
  have hw := h.profile_final
  have hx' := (h.final.smooth.space T).continuous
  have hj := (h.final.smooth.space_smooth.space T).continuous
  have hc := (hw.derivative.1.continuous.comp hx').pow 2
  have he := (hw.1.continuous.comp hx').abs
  refine ((hc.continuousOn.div he.continuousOn ?_).mul hj.continuousOn).intervalIntegrable
  intro v hv
  have hh : v ∈ Ioo l r :=
    ⟨(lt_min hx.1 hy.1).trans_le hv.1,hv.2.trans_lt (max_lt hx.2 hy.2)⟩
  exact abs_ne_zero.mpr ((h.zero_iff v).not.mpr (a.interior _ hh))

theorem trimmed_change (a : SignArc (w 0) l r) (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    (∫ s in X T x..X T y, density (w T) s) - (∫ s in x..y, density (w 0) s) =
      boundary w X T y - boundary w X T x + (∫ s in x..y, bulk w X T s) := by
  have hp := h.pull_int a hx hy
  have h₀ := a.fisher_int (norm_profile h.profile_initial) hx hy
  have hb := h.bulk_cont.intervalIntegrable (μ := volume) x y
  have hd (s : ℝ) (hs : s ∈ uIcc x y) :
      HasDerivAt (boundary w X T) (pull w X T s - density (w 0) s - bulk w X T s) s :=
    h.boundary_rate (a.interior s
      ⟨(lt_min hx.1 hy.1).trans_le hs.1,hs.2.trans_lt (max_lt hx.2 hy.2)⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hp.sub h₀).sub hb)
  rw [intervalIntegral.integral_sub (hp.sub h₀) hb,intervalIntegral.integral_sub hp h₀] at he
  unfold pull at he
  rw [h.substitute] at he
  exact sub_eq_iff_eq_add.mp he

theorem cut_change (a : SignArc (w 0) l r) (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    cut (w T) (X T l) (X T r) (X T x) (X T y) - cut (w 0) l r x y =
      (boundary w X T y - boundary w X T x) + (∫ s in x..y, bulk w X T s) +
      |deriv (w 0) l| * log ((X T x - X T l)/(x-l)) +
      |deriv (w 0) r| * log ((X T r - X T y)/(r-y)) := by
  rw [cut,cut,h.root_slope a.left,h.root_slope a.right,
    log_div (sub_pos.mpr (h.increasing hx.1)).ne' (sub_pos.mpr hx.1).ne',
    log_div (sub_pos.mpr (h.increasing hy.2)).ne' (sub_pos.mpr hy.2).ne']
  linear_combination h.trimmed_change a hx hy

end DeGregorio.RegularFlow

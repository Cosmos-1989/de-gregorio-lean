module
public import DeGregorio.FisherRemainder
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact finite-part formula with independent endpoints

The cuts may approach the two endpoints at different rates. This
allows a change of variables by a material map without having to
match the two physical widths.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
namespace Fisher

def cut (f : ℝ → ℝ) (l r x y : ℝ) :=
  (∫ t in x..y, density f t) + |deriv f l| * log (x-l) + |deriv f r| * log (r-y)

def part (f : ℝ → ℝ) (l r : ℝ) :=
  (∫ t in l..r, remainder f l r t) + (|deriv f l|+|deriv f r|)*log (r-l)

theorem pole_left {l x y : ℝ} (hx : l < x) (hy : l < y) (s : ℝ) :
    IntervalIntegrable (fun t => s/(t-l)) volume x y ∧
    (∫ t in x..y, s/(t-l)) = s * (log (y-l)-log (x-l)) := by
  have hp : ContinuousOn (fun t : ℝ => s/(t-l)) (uIcc x y) :=
    continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
      (fun _ ht => sub_ne_zero.mpr ((lt_min hx hy).trans_le ht.1).ne')
  refine ⟨hp.intervalIntegrable,?_⟩
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right
    (fun u : ℝ => u⁻¹),integral_inv (by
      exact fun h => (lt_min (sub_pos.mpr hx) (sub_pos.mpr hy)).not_ge h.1),
    log_div (sub_pos.mpr hy).ne' (sub_pos.mpr hx).ne']

theorem pole_right {r x y : ℝ} (hx : x < r) (hy : y < r) (s : ℝ) :
    IntervalIntegrable (fun t => s/(r-t)) volume x y ∧
    (∫ t in x..y, s/(r-t)) = s * (log (r-x)-log (r-y)) := by
  have hp : ContinuousOn (fun t : ℝ => s/(r-t)) (uIcc x y) :=
    continuousOn_const.div (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => sub_ne_zero.mpr (ht.2.trans_lt (max_lt hx hy)).ne')
  refine ⟨hp.intervalIntegrable,?_⟩
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => u⁻¹),integral_inv (by
      exact fun h => (lt_min (sub_pos.mpr hy) (sub_pos.mpr hx)).not_ge h.1),
    log_div (sub_pos.mpr hx).ne' (sub_pos.mpr hy).ne']

end Fisher

namespace SignArc
open Fisher
variable {f : ℝ → ℝ} {B l r : ℝ} (a : SignArc f l r) (h : Flux.Profile f B)
include a h

theorem fisher_int {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    IntervalIntegrable (density f) volume x y := by
  have hc : Continuous (deriv f) := by
    have hl : LipschitzWith ⟨B,h.pos.le⟩ (deriv f) := LipschitzWith.of_dist_le_mul
      (fun u v => by rw [Real.dist_eq,Real.dist_eq]; exact h.lip _ _)
    exact hl.continuous
  refine ((hc.pow 2).continuousOn.div h.diff.continuous.abs.continuousOn ?_).intervalIntegrable
  intro t ht
  exact abs_ne_zero.mpr (a.interior t ⟨(lt_min hx.1 hy.1).trans_le ht.1,
    ht.2.trans_lt (max_lt hx.2 hy.2)⟩)

theorem cut_eq {x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    cut f l r x y = (∫ t in x..y, remainder f l r t) +
      |deriv f l| * log (y-l) + |deriv f r| * log (r-x) := by
  obtain ⟨hi,he⟩ := pole_left hx.1 hy.1 |deriv f l|
  obtain ⟨hj,hg⟩ := pole_right hx.2 hy.2 |deriv f r|
  have hk := a.fisher_int h hx hy
  unfold cut remainder
  rw [intervalIntegral.integral_sub (hk.sub hi) hj,intervalIntegral.integral_sub hk hi,he,hg]
  ring

end SignArc
end DeGregorio

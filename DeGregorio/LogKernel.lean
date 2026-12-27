module
public import DeGregorio.Majorant
public import DeGregorio.Interval
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A logarithmic derivative majorizes the mixed kernel

The mixed derivative below is an iterated derivative of the actual
function G, with the shift held fixed. The logarithmic factors r and s
are included before comparing with the density symbol.
-/

@[expose] public section
open Real Filter Topology
namespace DeGregorio.Mixed

noncomputable def W (r s h : ℝ) := √(r * s) / (r + s + h)

noncomputable def G (r s h : ℝ) := 8 * W r s h ^ 3 + (9 - 4 * (99 / 100)) * W r s h

noncomputable def H (r s h : ℝ) : ℝ :=
  let d := r + s + h
  (r * s) ^ 2 * √(r * s) * (96 / d ^ 5 - 2 * (99 / 100) / d ^ 3 *
    ((d + 2 * r) / (r ^ 2 * (s + h)) + (d + 2 * s) / (s ^ 2 * (r + h))))

variable {r s h : ℝ}

theorem W_sq (hr : 0 < r) (hs : 0 < s) (h : ℝ) :
    W r s h ^ 2 = r / (r + s + h) * (s / (r + s + h)) := by
  unfold W
  rw [div_pow, sq_sqrt (mul_pos hr hs).le, div_mul_div_comm, sq (r + s + h)]

theorem W_deriv_left (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    HasDerivAt (fun x => W x s h) (W r s h * (1 / 2 - r / (r + s + h)) / r) r := by
  have hd : 0 < r + s + h := by positivity
  have hq : 0 < √(r * s) := sqrt_pos.mpr (mul_pos hr hs)
  have d := hasDerivAt_id' r
  have h₁ : HasDerivAt (fun x => √(x * s)) (√(r * s) / (2 * r)) r := by
    convert (d.mul_const s).sqrt (mul_pos hr hs).ne' using 1
    field_simp
    rw [sq_sqrt (mul_pos hr hs).le]
  convert h₁.fun_div ((d.add_const s).add_const h) hd.ne' using 1 <;> try rfl
  unfold W
  field_simp

theorem W_deriv_right (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    HasDerivAt (fun y => W r y h) (W r s h * (1 / 2 - s / (r + s + h)) / s) s := by
  have hsymm (y : ℝ) : W r y h = W y r h := by unfold W; rw [mul_comm r, add_comm r]
  simp only [hsymm, add_comm r s]
  exact W_deriv_left hs hr hh

theorem G_deriv_right (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    s * deriv (fun y => G r y h) s =
      (24 * W r s h ^ 2 + (9 - 4 * (99 / 100))) * W r s h * (1 / 2 - s / (r + s + h)) := by
  have dw := W_deriv_right hr hs hh
  have dg := ((dw.fun_pow 3).const_mul 8).fun_add (dw.const_mul (9 - 4 * (99 / 100)))
  unfold G
  rw [dg.deriv]
  norm_num
  field_simp
  ring

theorem G_mixed (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    r * deriv (fun x => s * deriv (fun y => G x y h) s) r =
      W r s h * comparisonSymbol (r / (r + s + h)) (s / (r + s + h)) := by
  have hd : 0 < r + s + h := by positivity
  have he : (fun x => s * deriv (fun y => G x y h) s) =ᶠ[𝓝 r]
      (fun x => (24 * W x s h ^ 2 + (9 - 4 * (99 / 100))) * W x s h *
        (1 / 2 - s / (x + s + h))) :=
    (lt_mem_nhds hr).mono (fun _ hx => G_deriv_right hx hs hh)
  have dw := W_deriv_left hr hs hh
  have dc := ((dw.fun_pow 2).const_mul 24).add_const (9 - 4 * (99 / 100))
  have dy := ((hasDerivAt_const r s).fun_div
    (((hasDerivAt_id' r).add_const s).add_const h) hd.ne').const_sub (1 / 2)
  rw [he.deriv_eq, ((dc.fun_mul dw).fun_mul dy).deriv]
  calc
    _ = W r s h * ((72 * W r s h ^ 2 + (9 - 4 * (99 / 100))) *
          (1 / 2 - r / (r + s + h)) * (1 / 2 - s / (r + s + h)) +
        (24 * W r s h ^ 2 + (9 - 4 * (99 / 100))) *
          (r / (r + s + h) * (s / (r + s + h)))) := by
      norm_num
      field_simp
      ring
    _ = _ := by unfold comparisonSymbol; rw [W_sq hr hs h]

set_option maxHeartbeats 800000 in
theorem H_symbol (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    H r s h = W r s h * densitySymbol (r / (r + s + h)) (s / (r + s + h)) := by
  have hd : 0 < r + s + h := by positivity
  have h₁ : 1 - r / (r + s + h) = (s + h) / (r + s + h) := by field_simp; ring
  have h₂ : 1 - s / (r + s + h) = (r + h) / (r + s + h) := by field_simp; ring
  unfold H W densitySymbol
  rw [h₁, h₂]
  dsimp only
  field_simp

/-- The pointwise majorization (10.2), strict even at coincident centers. -/
theorem kernel_majorant (hr : 0 < r) (hs : 0 < s) (hh : 0 ≤ h) :
    H r s h < r * deriv (fun x => s * deriv (fun y => G x y h) s) r := by
  have hd : 0 < r + s + h := by positivity
  rw [H_symbol hr hs hh, G_mixed hr hs hh]
  refine mul_lt_mul_of_pos_left
    (normalized_majorant (div_pos hr hd) (div_pos hs hd) ?_) (by unfold W; positivity)
  rw [← add_div, div_le_iff₀ hd]
  linarith only [hh]

end DeGregorio.Mixed

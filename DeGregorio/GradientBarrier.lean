module
public import DeGregorio.FlatEnergy

/-!
# A gradient barrier with a negative energy term

Differentiating in the label first avoids any differentiation of a
singular integral in time. The curvature estimate supplies the only
cross-term bound.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio.Flat
open Flow

theorem decreasing {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hd : ∀ s ∈ Icc 0 T, ∃ d, HasDerivAt f d s ∧ d ≤ 0) : f T ≤ f 0 := by
  have he := integral_le_boundary hT (f := fun _ => 0) (g := fun s => -f s)
    continuousOn_const (fun s hs => by
      obtain ⟨d, hh, hn⟩ := hd s hs
      exact ⟨_,hh.fun_neg,neg_nonneg.mpr hn⟩)
  rw [intervalIntegral.integral_zero] at he
  linarith only [he]

namespace Window
variable {w u X : Field} {a b T x : ℝ} (h : Window w u X a b T)
include h

theorem strain_pos (hx : x ∈ Icc a b) : 0 < dx u T (X T x) :=
  zero_lt_one.trans_le (h.strain (right_mem_Icc.mpr h.time) hx)

theorem ratio_nonneg (hx : x ∈ Icc a b) : 0 ≤ ratio w u X T x :=
  div_nonneg (h.density_nonneg x) (h.strain_pos hx).le

theorem mean_small (hx : x ∈ Icc a b) :
    12 * Fourier.mean (w 0) ^ 2 ≤ dx u T (X T x) ^ 2 := by
  have he := h.large T (right_mem_Icc.mpr h.time) x hx
  unfold threshold at he
  have hq := pow_le_pow_left₀ (by positivity) he 2
  nlinarith only [hq, sq_abs (Fourier.mean (w 0)), abs_nonneg (Fourier.mean (w 0)),
    sq_nonneg (Fourier.mean (w 0))]

theorem dissipation (hx : x ∈ Icc a b) :
    ∃ d, HasDerivAt (fun t => correctedSlope w u X t x - 6 / 5 * ratio w u X t x +
      1 / 20 * cost w u X t x) d T ∧ d ≤ 0 := by
  obtain ⟨hp,hl,hd⟩ := h.final.curvature (X T x)
  refine ⟨_, ((h.slope_rate x).fun_sub ((h.ratio_rate hx).const_mul (6 / 5))).fun_add
    ((h.density_smooth.time_primitive T x).const_mul (1 / 20)), ?_⟩
  exact gradient_dissipation (h.jac_pos x).le (h.strain_pos hx) (h.mean_small hx)
    hp ((div_nonneg (sq_nonneg _) (by norm_num)).trans hl) hd _ _ _

theorem gradient (hx : x ∈ Icc a b) :
    correctedSlope w u X T x ≤ dx (dx (dx u)) 0 x + 6 / 5 * ratio w u X T x -
      cost w u X T x / 20 := by
  have he := decreasing h.time
    (f := fun t => correctedSlope w u X t x - 6 / 5 * ratio w u X t x +
      1 / 20 * cost w u X t x)
    (fun _ ht => (h.restrict ht).dissipation hx)
  have hz : cost w u X 0 x = 0 := by simp [cost, primitive]
  have hg : correctedSlope w u X 0 x = dx (dx (dx u)) 0 x := by
    simp [correctedSlope, h.initial_jets.1, h.final.initial, primitive]
  rw [hz, hg] at he
  linarith only [he, (h.restrict (left_mem_Icc.mpr h.time)).ratio_nonneg hx]

end Window
end DeGregorio.Flat

module
public import DeGregorio.ShiftedWeight

/-!
# Translation of the outer part of the Hilbert transform

Both integrals use the same source interval. The two errors from
displacing that interval tend to zero before the radius r varies.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Line

theorem Line.window_diff {f : ℝ → ℝ} {r U x z y b : ℝ} (hf : Continuous f)
    (hr : 0 < r) (hu : 0 ≤ U) (hh : r ≤ 1/4) (hd : |x-z| = r)
    (hx : |x-y| ≤ r) (hz : |z-y| ≤ r)
    (hw : ∀ v, |f v| ≤ max r |v-z| * U ∧ |f v| ≤ 2*π*U) (hb : 0 < b) :
    |window f (y-b) (y+b) r x - window f (y-b) (y+b) r z| ≤ 64*U*r*(4*|log r|) := by
  have hi := (window_int hf (l := y-b) (b := y+b) hr x).sub (window_int hf hr z)
  have hj := (weight_cont hr y).intervalIntegrable (μ := volume) (y-b) (y+b)
  have hl : y-b ≤ y+b := by linarith
  rw [window,window,← intervalIntegral.integral_sub (window_int hf hr x) (window_int hf hr z)]
  refine (intervalIntegral.abs_integral_le_integral_abs hl).trans ?_
  have he := intervalIntegral.integral_mono_on hl hi.abs (hj.const_mul (64*U*r))
    (fun v _ => by
      rw [← mul_sub]
      exact shift_pole hr hu hh hd hx hz (hw v).1 (hw v).2)
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left (both_weights hr hh hb y) (by positivity))

namespace Flux.Test
variable {f : ℝ → ℝ} {P r U x z y : ℝ} (h : Test f P)
include h

theorem outer_limit (hr : 0 < r) (hx : x ∈ Icc (y-r) y) :
    Tendsto (fun b => window f (y-b) (y+b) r x) atTop (𝓝 (transform f x - band f r x)) := by
  have ht : Tendsto (fun b : ℝ => (4*P*r+tailCost P)/b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop (2*r)] with b hb hc
  exact h.window_error hr hb hc hx

theorem outer_capped (hr : 0 < r) (hu : 0 ≤ U) (hh : r ≤ 1/4) (hd : |x-z| = r)
    (hw : ∀ v, |f v| ≤ max r |v-z| * U ∧ |f v| ≤ 2*π*U) :
    |(transform f x - band f r x) - (transform f z - band f r z)| ≤ 64*U*r*(4*|log r|) := by
  let m := max x z
  have hi := abs_le.mp hd.le
  have hx : x ∈ Icc (m-r) m := by
    refine ⟨sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [hi.1])),le_max_left _ _⟩
  have hz : z ∈ Icc (m-r) m := by
    refine ⟨sub_le_iff_le_add.mpr (max_le (by linarith [hi.2]) (by linarith)),le_max_right _ _⟩
  refine le_of_tendsto (((h.outer_limit hr hx).sub (h.outer_limit hr hz)).abs) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  exact window_diff h.cont hr hu hh hd
    (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩) hw hb

theorem outer_root (hr : 0 < r) (hu : 0 ≤ U) (hh : r ≤ 1/4) (hd : |x-z| = r)
    (hw : ∀ v, |f v| ≤ |v-z| * U ∧ |f v| ≤ 2*π*U) :
    |(transform f x - band f r x) - (transform f z - band f r z)| ≤ 64*U*r*(4*|log r|) :=
  h.outer_capped hr hu hh hd (fun v => ⟨(hw v).1.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hu),(hw v).2⟩)

end Flux.Test
end DeGregorio

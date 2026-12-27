module
public import DeGregorio.LogPotential

/-!
# Local cancellation in the Hilbert transform on the line

Pair the two points at distance t before sending the inner radius
to zero. The paired integrand is bounded uniformly in the center.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def delta (f : ℝ → ℝ) (x t : ℝ) := (f (x-t) - f (x+t)) / t

def band (f : ℝ → ℝ) (b x : ℝ) :=
  ∫ t in (0:ℝ)..b, delta f x t

structure Regular (f : ℝ → ℝ) (L : ℝ) : Prop where
  cont : Continuous f
  nonneg : 0 ≤ L
  lip : Flux.Lip f L

theorem delta_fixed {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Continuous (fun x => delta f x t) := by unfold delta; fun_prop

theorem delta_meas {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    Measurable (delta f x) :=
  ((hf.measurable.comp (measurable_const.sub measurable_id)).sub
    (hf.measurable.comp (measurable_const.add measurable_id))).div measurable_id

namespace Regular
variable {f : ℝ → ℝ} {L : ℝ} (h : Regular f L)
include h

theorem delta_le (x t : ℝ) : |delta f x t| ≤ 2*L := by
  have hl := h.nonneg
  by_cases ht : t = 0
  · simp only [ht,delta,div_zero,abs_zero]
    positivity
  have he := h.lip (x-t) (x+t)
  rw [show x-t-(x+t) = -(2*t) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    at he
  rw [delta,abs_div,div_le_iff₀ (abs_pos.mpr ht)]
  exact he.trans_eq (by ring)

theorem delta_int (x a b : ℝ) : IntervalIntegrable (delta f x) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (C := 2*L) (s := uIoc a b)).integrable.mono'
    (delta_meas h.cont x).aestronglyMeasurable (Eventually.of_forall fun t => h.delta_le x t)

theorem band_bound (x : ℝ) {b : ℝ} (hb : 0 ≤ b) : |band f b x| ≤ 2*L*b := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
    (f := delta f x) (C := 2*L) (fun t _ => h.delta_le x t)
  rwa [norm_eq_abs,sub_zero,abs_of_nonneg hb] at he

theorem band_cont {b : ℝ} (hb : 0 ≤ b) : Continuous (band f b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold ContinuousAt band
  simp only [intervalIntegral.integral_of_le hb]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => 2*L)
    (Eventually.of_forall fun y => (delta_meas h.cont y).aestronglyMeasurable)
    (Eventually.of_forall fun y => Eventually.of_forall fun t => h.delta_le y t)
    (integrable_const _) (Eventually.of_forall fun t => (delta_fixed h.cont t).tendsto x)

theorem band_small (x : ℝ) : Tendsto (fun a => band f a x) (𝓝[>] 0) (𝓝 0) := by
  have he := (tendsto_id.mono_left
    (nhdsWithin_le_nhds (a := 0) (s := Ioi (0:ℝ)))).const_mul (2*L)
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact h.band_bound x (mem_Ioi.mp ha).le

end Regular
end DeGregorio.Line

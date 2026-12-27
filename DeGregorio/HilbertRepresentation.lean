module
public import DeGregorio.BandFrequency

/-!
# From the universal cover to the periodic Fourier multiplier

The symmetric integral on the real line, divided by pi, has symbol
$-i\,\mathrm{sgn}(n)$, also at frequency zero. Fourier uniqueness
for continuous periodic functions then identifies any given strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Fourier

namespace Line

def periodicH (f : ℝ → ℝ) (x : ℝ) := π⁻¹ * transform f x

theorem symbol_limit (n : ℤ) (z : ℂ) :
    Tendsto (fun b => -2 * Complex.I * z * (scaledSine n b : ℂ)) atTop
      (𝓝 ((π:ℂ) * (hilbertSymbol n * z))) := by
  rcases lt_trichotomy 0 n with hn|hn|hn
  · have ht := (scaled_pos (by exact_mod_cast hn : 0 < (n:ℝ))).ofReal.const_mul
      (-2*Complex.I*z)
    rw [hilbertSymbol,ite_eq_left hn]
    convert ht using 2
    push_cast
    ring
  · subst n
    simp [scaledSine,hilbertSymbol]
  have ht := (scaled_neg (by exact_mod_cast hn : (n:ℝ) < 0)).ofReal.const_mul
    (-2*Complex.I*z)
  rw [hilbertSymbol,ite_eq_right hn.not_gt,ite_eq_left hn]
  convert ht using 2
  push_cast
  ring

theorem coeff_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {A : ℝ}
    (h : ∀ x, |f x - g x| ≤ A) (n : ℤ) : ‖coeff f n - coeff g n‖ ≤ A := by
  rw [← coeff_sub hf hg]
  refine (norm_bound _ n).trans ?_
  have he := intervalIntegral.integral_mono_on two_pi_pos.le
    ((hf.sub hg).abs.intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := A)) (fun x _ => h x)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/(2*π))).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

end Line

open Line
namespace Flux.Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem transform_coeff (n : ℤ) :
    coeff (transform f) n = (π:ℂ) * (hilbertSymbol n * coeff f n) := by
  have ht : Tendsto (fun b => coeff (band f b) n) atTop (𝓝 (coeff (transform f) n)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hs : Tendsto (fun b : ℝ => tailCost P/b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    rw [norm_sub_rev]
    exact coeff_close h.transform_cont (h.regular.band_cont hb.le)
      (fun x => h.approximation x hb) n
  refine tendsto_nhds_unique ht ((symbol_limit n (coeff f n)).congr' ?_)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (band_coeff h hb n).symm

theorem periodicH_hilbert : Hilbert f (periodicH f) := by
  intro n
  unfold periodicH
  rw [coeff_scale,h.transform_coeff,Complex.ofReal_inv,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr pi_ne_zero)]

theorem periodicH_cont : Continuous (periodicH f) := h.transform_cont.const_mul _

theorem periodicH_periodic : Function.Periodic (periodicH f) (2*π) :=
  fun x => congrArg (π⁻¹ * ·) (h.transform_periodic x)

theorem identify {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g (2*π))
    (he : Hilbert f g) : g = periodicH f :=
  continuous_ext hg h.periodicH_cont hp h.periodicH_periodic
    (fun n => (he n).trans (h.periodicH_hilbert n).symm)

end Flux.Test
end DeGregorio

module
public import DeGregorio.CorrelationBand
public import DeGregorio.FisherDerivative

/-!
# The ordered-pair formula for the Fisher derivative

The two evaluations of the same truncated correlation have limits
given respectively by the strain and by the absolutely convergent
signed interaction.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher
open Line

theorem transform_interaction {f : ℝ → ℝ} (hf : SmoothDatum f) :
    -(∫ x in (0:ℝ)..2*π, |f x| * transform (deriv (deriv f)) x) = 4 * interaction f := by
  obtain ⟨P,hg⟩ := Flux.test_of_smooth hf.derivative.derivative
  refine tendsto_nhds_unique ?_ (second_limit hf)
  apply (band_pair_limit hf hg).neg.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  exact (band_swap hf.1.continuous hg (inv_pos.mpr (zero_lt_one.trans_le hb))
    ((inv_le_one_of_one_le₀ hb).trans hb)).symm

theorem source_pair {f q : ℝ → ℝ} (hf : SmoothDatum f) (hq : SmoothDatum q)
    (hh : Hilbert f q) : source f q = 8/π * interaction f := by
  have hv := Fourier.derivative_hilbert hf.derivative hq.derivative
    (Fourier.derivative_hilbert hf hq hh)
  obtain ⟨P,hg⟩ := Flux.test_of_smooth hf.derivative.derivative
  have hs := hq.derivative.derivative
  have he := transform_eq hg hs.1.continuous hs.2 hv
  have hk : (∫ x in (0:ℝ)..2*π, |f x| * transform (deriv (deriv f)) x) =
      π * ∫ x in (0:ℝ)..2*π, |f x| * deriv (deriv q) x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr ?_
    intro x _
    dsimp only
    rw [← he,mul_left_comm]
  have hi := transform_interaction hf
  rw [hk] at hi
  rw [source,div_mul_eq_mul_div,eq_div_iff pi_ne_zero]
  linarith only [hi]

theorem signed_rate {f q : ℝ → ℝ} (hf : SmoothDatum f) (hq : SmoothDatum q)
    (hh : Hilbert f q) (c : ℝ) :
    rate f q c = 2*rootSum f c q + 8/π * interaction f := by
  rw [rate,source_pair hf hq hh,add_comm]

end DeGregorio.Fisher

namespace DeGregorio.RegularFlow
open Fisher
variable {w u X : Field} {T c t : ℝ} (h : RegularFlow w u X T)
include h

theorem final_pair (c : ℝ) :
    rate (w T) (dx u T) (X T c) =
      2*rootSum (w T) (X T c) (dx u T) + 8/π * interaction (w T) :=
  signed_rate h.profile_final
    ⟨h.final.hu.space_smooth.space T,h.final.pu.space T⟩ h.final.strain.self_of_nhds _

theorem fisher_pair_deriv (hc : w 0 c = 0) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (total w X c) (2*rootSum (w t) (X t c) (dx u t) + 8/π * interaction (w t)) t := by
  rw [← (h.shrink (Ioo_subset_Icc_self ht)).final_pair c]
  exact h.fisher_deriv hc ht

end DeGregorio.RegularFlow

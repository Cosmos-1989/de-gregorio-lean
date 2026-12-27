module
public import DeGregorio.FourierLimit

/-! # The limiting evolution at every frequency, including zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

namespace Scheme
variable {w u : SeqField} {B : ℝ} {f : ℝ → ℝ} (h : Scheme w u f B)
include h

theorem start : limit w 0 = f := by
  have h₀ : 0 ∈ domain B := abs_lt.mp (by rw [abs_zero]; exact life_pos (h 0).B_nonneg)
  apply Fourier.ext (h.all_w.smooth_slice h₀) (h 0).start
  intro k
  apply tendsto_nhds_unique (h.all_w.coeff_limit h₀ k)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem k] with n hn
  exact (by simpa only [ite_eq_left hn,one_smul] using ((h n).initial k).symm)

theorem gauge {t : ℝ} (ht : t ∈ domain B) : (∫ x in (0:ℝ)..2*π, limit u t x) = 0 := by
  have e : coeff (limit u t) 0 = 0 := by
    apply tendsto_nhds_unique (h.all_u.coeff_limit ht 0)
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by simp [Fourier.zero,(h n).gauge t]
  rw [Fourier.zero,Complex.ofReal_eq_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

theorem hilbert {t : ℝ} (ht : t ∈ domain B) : Hilbert (limit w t) (dx (limit u) t) := by
  rw [h.all_u.dx_limit ht]
  intro k
  apply tendsto_nhds_unique (h.all_u.X.coeff_limit ht k)
  exact ((h.all_w.coeff_limit ht k).const_mul (hilbertSymbol k)).congr'
    (Eventually.of_forall fun n => ((h n).strain t k).symm)

theorem source {t : ℝ} (ht : t ∈ domain B) :
    dt (limit w) t = rhs (limit u t) (limit w t) := by
  rw [h.all_w.dt_limit ht,← nonlinear_limit h.all_w h.all_u ht]
  have hw := h.all_w.D
  have hg := h.all_w.nonlinear h.all_u
  apply Fourier.ext (hw.smooth_slice ht) (hg.smooth_slice ht)
  intro k
  apply tendsto_nhds_unique (hw.coeff_limit ht k)
  apply (hg.coeff_limit ht k).congr'
  filter_upwards [eventually_mem k] with n hn
  simpa only [ite_eq_left hn,one_smul] using (h.projected n t ht k).symm

end Scheme
end DeGregorio.Galerkin

module
public import DeGregorio.ProjectionRate
public import DeGregorio.PeriodEmbedding

/-! # An energy estimate uniform in the Galerkin dimension -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

theorem third_eq (f : ℝ → ℝ) : iteratedDeriv 3 f = third f := by
  simp only [show 3 = (0:ℕ)+1+1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero,third]

theorem Projects.third {N : ℕ} {f g : ℝ → ℝ} {c : ℝ} (h : Projects N c f g)
    (hf : SmoothDatum f) (hg : SmoothDatum g) : Projects N c (third f) (third g) := by
  simpa only [third_eq] using h.jet hf hg 3

namespace Approx
variable {N : ℕ} {w u : Field} {f : ℝ → ℝ} {R : ℝ} (h : Approx w u N f R)
include h

theorem w_data (t : ℝ) : SmoothDatum (w t) := ⟨h.hw.space t,h.pw t⟩
theorem u_data (t : ℝ) : SmoothDatum (u t) := ⟨h.hu.space t,h.pu t⟩
theorem dw_data (t : ℝ) : SmoothDatum (dt w t) := ⟨h.hw.time_smooth.space t,h.pw.time t⟩

theorem initial_square (hf : SmoothDatum f) : square (w 0) ≤ square f := by
  have h₀ := h.w_data 0
  have h' := h.initial.third hf h₀
  exact add_le_add (h.initial.contract (by simp) hf.1.continuous h₀.1.continuous)
    (h'.contract (by simp) hf.derivative.derivative.derivative.1.continuous
      h₀.derivative.derivative.derivative.1.continuous)

theorem projected {t c : ℝ} (hp : Projects N c (rhs (u t) (w t)) (dt w t)) :
    pairing (w t) (dt w t) = c*pairing (w t) (rhs (u t) (w t)) := by
  have hw := h.w_data t
  have hg := h.dw_data t
  have hs := rhs_smooth (h.u_data t) hw
  have b : Supported N (third (w t)) := by
    rw [← third_eq]
    exact (h.support t).jet hw 3
  unfold pairing
  rw [hp.rate_eq (h.support t) hs.1.continuous hg.1.continuous hw.1.continuous,
    (hp.third hs hg).rate_eq b hs.derivative.derivative.derivative.1.continuous
      hg.derivative.derivative.derivative.1.continuous hw.derivative.derivative.derivative.1.continuous,
    mul_add]

theorem reciprocal_rate {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    ∃ d, HasDerivAt (fun s => (1 + square (w s))⁻¹) d t ∧ |d| ≤ 248 := by
  obtain ⟨c,hc,_,hp⟩ := h.ode t ht
  have b := embedded (h.w_data t) (h.u_data t).derivative (h.strain t)
  have he := pairing_bound (h.u_data t) (h.w_data t) (h.strain t)
    (fun r _ => (b r).1) (fun r _ => (b r).2)
  have hn := square_nonneg (w t)
  have hi := add_pos_of_pos_of_nonneg one_pos hn
  refine ⟨_,((square_deriv h.hw t).const_add 1).inv hi.ne',?_⟩
  rw [abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hi),div_le_iff₀ (sq_pos_of_pos hi),
    h.projected hp, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans
    (he.trans (by linarith only [hn]))

end Approx
end DeGregorio.Galerkin

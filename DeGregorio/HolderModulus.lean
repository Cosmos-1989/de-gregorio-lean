module
public import DeGregorio.HolderBand

/-! # Three-quarter strain modulus with explicit error -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Line


variable {f q : ℝ → ℝ} {z x r A P R : ℝ}

theorem holder.band_bound (h : holder f z A) (ha : 0 ≤ A) (ht : Flux.Test f P)
    (hf : SmoothDatum f) (hg : Energy.mass (deriv f) ≤ 8*R^2) (hr : 1 ≤ R)
    (hb : (R^4)⁻¹ ≤ r) (hu : r ≤ 1) (hx : |x-z| ≤ r) :
    |band f r x| ≤ 16*A*rho r*log R+8/R := by
  have hp := zero_lt_one.trans_le hr
  have hh := h.middle ha ht (by positivity) hb hx
  have hs := rho_nn r
  have hv := mul_le_mul_of_nonneg_left (log_four hr hb hu).2
    (show 0 ≤ 4*A*rho r by positivity)
  have he := (abs_add_le _ _).trans (add_le_add hh (inner_tiny hf hr hg x))
  rw [sub_add_cancel] at he
  linarith only [he,hv]

theorem holder.modulus (h : holder f z A) (ha : 0 ≤ A) (hf : SmoothDatum f)
    (hq : SmoothDatum q) (hh : Hilbert f q) (hg : Energy.mass (deriv f) ≤ 8*R^2)
    (hr : 1 ≤ R) (hd : |x-z| = r) (hu : r ≤ 1/4) :
    |q x-q z| ≤ 1056*A*rho r*log R+16/R := by
  have hp := zero_lt_one.trans_le hr
  have hs := rho_nn r
  have hl := log_nonneg hr
  rcases le_total r ((R^4)⁻¹) with hb | hb
  · have hq' : Energy.mass (deriv q) ≤ 8*R^2 :=
      (Energy.hilbert hf.derivative.1.continuous hq.derivative.1.continuous
        (Fourier.derivative_hilbert hf hq hh)).trans hg
    apply (half_power hq hp.le hq' x z).trans
    rw [hd]
    refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hb) (by positivity : 0 ≤ 4*R)).trans ?_
    rw [sqrt_inv,show R^4 = (R^2)^2 by ring,sqrt_sq (sq_nonneg R)]
    apply le_add_of_nonneg_of_le (by positivity)
    field_simp
    norm_num
  have ht : 0 < r := lt_of_lt_of_le (by positivity) hb
  obtain ⟨P,t⟩ := Flux.test_of_smooth hf
  have ho := h.outer ha ht hu hd t
  have hu' : r ≤ 1 := by linarith
  have hi := (abs_sub _ _).trans (add_le_add (h.band_bound ha t hf hg hr hb hu' hd.le)
    (h.band_bound ha t hf hg hr hb hu' (x := z) (by simpa using ht.le)))
  apply scale_back
  rw [mul_sub,transform_eq t hq.1.continuous hq.2 hh x,transform_eq t hq.1.continuous hq.2 hh z]
  have he := (abs_add_le _ _).trans (add_le_add ho hi)
  rw [show transform f x - band f r x - (transform f z - band f r z) +
    (band f r x-band f r z) = transform f x - transform f z by ring] at he
  linarith only [he,mul_le_mul_of_nonneg_left (log_four hr hb hu').1
    (show 0 ≤ 256*A*rho r by positivity),show 16/R = 8/R+8/R by ring]

open scoped ContDiff

theorem holder_modulus {f q : ℝ → ℝ} {z R A : ℝ}
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π))
    (hq : ContDiff ℝ ∞ q) (pq : Function.Periodic q (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) n)
    (hg : (∫ t in (0:ℝ)..2*π, (deriv f t)^2) ≤ 8*R^2)
    (hr : 1 ≤ R) (ha : 0 ≤ A)
    (h : ∀ x, |f x| ≤ A*√(|x-z| * √|x-z|) ∧ |f x| ≤ 4*A)
    (x : ℝ) (hu : |x-z| ≤ 1/4) :
    |q x-q z| ≤ 1056*A*√(|x-z| * √|x-z|)*log R + 16/R :=
  holder.modulus h ha ⟨hf,pf⟩ ⟨hq,pq⟩ hh hg hr rfl hu

end DeGregorio.Boost

module
public import DeGregorio.LogContinuation

/-! # Elementary periodic Sobolev embedding and the lower derivatives -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

variable {f g : ℝ → ℝ}

theorem small_value (hf : Continuous f) : ∃ y : ℝ, f y^2 ≤ mass f := by
  have h : Continuous (fun x => f x ^ 2) := hf.pow 2
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr two_pi_pos.le)
    h.continuousOn
  refine ⟨y,?_⟩
  have e : (∫ _ in (0:ℝ)..2*π, f y^2) ≤ mass f :=
    intervalIntegral.integral_mono_on two_pi_pos.le intervalIntegrable_const
      (h.intervalIntegrable _ _) (fun _ hx => hy hx)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  exact le_trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith [pi_gt_three])) e

theorem embed (hf : SmoothDatum f) (x : ℝ) :
    f x^2 ≤ 16*(mass f + mass (deriv f)) := by
  obtain ⟨y,hy⟩ := small_value hf.1.continuous
  have hg : SmoothDatum (fun z => f z - f y) :=
    ⟨hf.1.sub contDiff_const,fun z => by simp only [hf.2 z]⟩
  have hh := Fisher.zero_sup_square hg (z:=y) (sub_self _) x
  have ed : deriv (fun z => f z - f y) = deriv f := by
    funext z
    exact ((((contDiff_infty_iff_deriv.mp hf.1).1 z).hasDerivAt).sub_const _).deriv
  unfold Fisher.energy at hh
  rw [ed] at hh
  change (f x - f y)^2 ≤ 2*π * mass (deriv f) at hh
  nlinarith only [sq_nonneg (f x - 2*f y),hy,hh,nonneg f,
    mul_le_mul_of_nonneg_right pi_lt_four.le (nonneg (deriv f))]

theorem hilbert_embed (hf : SmoothDatum f) (hg : SmoothDatum g) (h : Hilbert f g) (x : ℝ) :
    g x^2 ≤ 16*(mass f + mass (deriv f)) :=
  (embed hg x).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hilbert hf.1.continuous hg.1.continuous h)
      (hilbert hf.derivative.1.continuous hg.derivative.1.continuous
        (derivative_hilbert hf hg h))) (by norm_num))

theorem embedded (hf : SmoothDatum f) (hg : SmoothDatum g) (h : Hilbert f g) (x : ℝ) :
    |f x| ≤ 4*(1+square f) ∧ |g x| ≤ 4*(1+square f) := by
  have he : mass (deriv f) ≤ mass (third f) :=
    (poincare hf.derivative (average_derivative hf)).trans
      (poincare hf.derivative.derivative (average_derivative hf.derivative))
  have b {z : ℝ} (hv : z^2 ≤ 16*(mass f + mass (deriv f))) : |z| ≤ 4*(1+square f) := by
    have hn := square_nonneg f
    have hi : z^2 ≤ 16*square f := by unfold square; linarith only [he,hv]
    nlinarith only [hi, hn, sq_abs z, sq_nonneg (|z|-2)]
  exact ⟨b (embed hf x),b (hilbert_embed hf hg h x)⟩

end DeGregorio.Galerkin

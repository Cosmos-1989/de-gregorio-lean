module
public import DeGregorio.FourierBasics

/-!
# Inversion and weighted summability

Two integrations by parts make the coefficients summable. Apply this
also to the second derivative to get the moment needed for the twice
differentiated pressure. Inversion uses the continuous Fourier series
theorem on AddCircle.
-/

@[expose] public section
noncomputable section
open Real Set Filter MeasureTheory
open scoped ComplexConjugate
namespace DeGregorio.Fourier

theorem summable {f : ℝ → ℝ} (h : SmoothDatum f) : Summable (coeff f) := by
  let C := (1 / (2 * π)) * ∫ x in (0 : ℝ)..(2 * π), |iteratedDeriv 2 f x|
  refine .of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left C) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have he := norm_bound (iteratedDeriv 2 f) n
  rw [jet h, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, sq_abs] at he
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (sq_pos_of_ne_zero hn'), mul_comm]
  exact he

theorem weighted {f : ℝ → ℝ} (h : SmoothDatum f) : Summable (fun n : ℕ =>
    (1 + (n : ℝ)) ^ 2 * (|(coeff f n).re| + |(coeff f n).im|)) := by
  have hs := ((summable h).norm.comp_injective Int.ofNat_injective).add
    ((summable (h.jet 2)).norm.comp_injective Int.ofNat_injective)
  refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hs.mul_left 4)
  change _ ≤ 4 * (‖coeff f n‖ + ‖coeff (iteratedDeriv 2 f) n‖)
  rw [jet h, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
    sq_abs, Int.cast_natCast]
  have hr := add_le_add (Complex.abs_re_le_norm (coeff f n)) (Complex.abs_im_le_norm (coeff f n))
  linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (1 + (n : ℝ))),
    mul_nonneg (sq_nonneg ((n : ℝ) - 1)) (norm_nonneg (coeff f n))]

theorem continuous_lift {f : ℝ → ℝ} (h : SmoothDatum f) :
    ∃ F : C(AddCircle (2 * π), ℂ), ∀ x : ℝ, F x = f x := by
  have hp : Function.Periodic (fun x => (f x : ℂ)) (2 * π) :=
    fun x => congrArg Complex.ofReal (h.2 x)
  refine ⟨⟨hp.lift, ?_⟩, fun x => hp.lift_coe x⟩
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2 * π))).continuous_iff.mpr
  exact h.1.continuous.ofReal

theorem inversion {f : ℝ → ℝ} (h : SmoothDatum f) (x : ℝ) :
    HasSum (fun n => coeff f n * basis n x) (f x : ℂ) := by
  obtain ⟨F,he⟩ := continuous_lift h
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have eq : AddCircle.fourierCoeff F = coeff f := by
    funext n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n 0, zero_add, integral_formula]
    simp_rw [he, smul_eq_mul]
    rfl
  have hh := AddCircle.hasSum_fourier_series_apply_of_summable (f := F)
    (eq.symm ▸ summable h) (x : AddCircle (2 * π))
  rw [eq, he] at hh
  exact hh

theorem real_series {f : ℝ → ℝ} (h : SmoothDatum f) (x : ℝ) :
    HasSum (fun n : ℕ => 2 * (coeff f n * basis n x).re) (f x + (coeff f 0).re) := by
  have hs := (Complex.hasSum_iff _ _ |>.mp (inversion h x).nat_add_neg).1
  simpa only [conj_coeff, basis_neg, ← map_mul, Complex.add_re, Complex.conj_re,
    Complex.ofReal_re, basis_zero, mul_one, two_mul] using hs

theorem identify {f : ℝ → ℝ} {c : ℤ → ℂ} (hf : SmoothDatum f)
    (hc : ∀ x : ℝ, HasSum (fun n => c n * basis n x) (f x : ℂ)) : coeff f = c := by
  obtain ⟨F,hF⟩ := continuous_lift hf
  let _ : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have heq : AddCircle.fourierCoeff F = coeff f := by
    funext n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral F n 0, zero_add, integral_formula]
    simp_rw [hF, smul_eq_mul]
    rfl
  rw [← heq]
  apply AddCircle.fourierCoeff_eq_of_hasSum
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [hF]
  simpa only [smul_eq_mul, mul_comm, basis] using hc x

theorem ext {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g)
    (h : ∀ n, coeff f n = coeff g n) : f = g := by
  funext x
  have he := inversion hf x
  simp_rw [h] at he
  exact Complex.ofReal_injective (he.unique (inversion hg x))

end DeGregorio.Fourier

module
public import DeGregorio.Tilt

/-!
# The length budget gives a power bound for expansion

Contract the whole label interval about a test point x, with contraction
factor Y(x)/(1+C). Every point in the image has Jacobian at least J(x)/4.
This avoids a choice between the left and right endpoints and applies
unchanged at both endpoints.
-/

@[expose] public section
open Set Real MeasureTheory Filter
open scoped Interval
namespace DeGregorio.Flat

private theorem contracted {a b x y θ C : ℝ} {F : ℝ → ℝ}
    (hc : 0 ≤ C) (hl : b - a ≤ 1) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hf : 0 ≤ F y) (hθ : 0 ≤ θ) (ht : θ ≤ 1)
    (hs : θ * (1 + C) ≤ Y F x) (hv : ConvexOn ℝ (Icc a b) (tilted F C a)) :
    Y F ((1 - θ) * x + θ * y) ≤ 2 * Y F x := by
  have he := hv.2 hx hy (sub_nonneg.mpr ht) hθ (by ring)
  simp only [smul_eq_mul, tilted] at he
  have hsq : (y - x) ^ 2 ≤ 1 := by
    have hab : |y - x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1,hx.2], by linarith [hy.2,hx.1]⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have hvar := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sub_nonneg.mpr ht) hsq) (mul_nonneg hc hθ)
  linarith only [he, hs, hvar, mul_le_mul_of_nonneg_left (Y_small hf) hθ,
    mul_nonneg hθ (Y_pos F x).le, mul_nonneg hc (sq_nonneg θ)]

private theorem jacobian_near {x z : ℝ} {F : ℝ → ℝ} (h : Y F z ≤ 2 * Y F x) :
    exp (F x) / 4 ≤ exp (F z) := by
  rcases le_total (F x) (F z) with hz|hz
  · linarith only [exp_pos (F x), exp_le_exp.mpr hz]
  have e : exp (49 / 50 * (F x - F z)) ≤ 2 := by
    rw [show 49 / 50 * (F x - F z) = -49 / 50 * F z - -49 / 50 * F x by ring,
      exp_sub, div_le_iff₀ (exp_pos _)]
    exact h
  have ht : exp (F x - F z) ≤ 2 ^ 2 := by
    have h' := pow_le_pow_left₀ (exp_pos _).le e 2
    rw [← exp_natCast_mul] at h'
    refine le_trans (exp_le_exp.mpr ?_) h'
    norm_num
    linarith
  rw [exp_sub, div_le_iff₀ (exp_pos _)] at ht
  linarith only [ht]

theorem contract_length {a b x C L : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hc : 0 ≤ C) (hl : b - a ≤ 1) (hx : x ∈ Icc a b)
    (hf : ∀ y ∈ Icc a b, 0 ≤ F y) (hv : ConvexOn ℝ (Icc a b) (tilted F C a))
    (hi : IntervalIntegrable (fun z => exp (F z)) volume a b)
    (hm : (∫ z in a..b, exp (F z)) ≤ L) :
    (b - a) * exp (F x / 50) ≤ 4 * (1 + C) * L := by
  let θ := Y F x / (1 + C)
  have hd : 0 < 1 + C := by positivity
  have hθ := div_pos (Y_pos F x) hd
  have ht : θ ≤ 1 := (div_le_one hd).mpr (by linarith [Y_small (hf x hx)])
  have he : θ * (1 + C) = Y F x := div_mul_cancel₀ _ hd.ne'
  let u := (1 - θ) * x + θ * a
  let v := (1 - θ) * x + θ * b
  have hu : a ≤ u := by
    dsimp [u]
    linarith only [mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht)]
  have hvb : v ≤ b := by
    dsimp [v]
    linarith only [mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht)]
  have huv : u ≤ v := add_le_add_right (mul_le_mul_of_nonneg_left hab.le hθ.le) _
  have hm' : (∫ z in u..v, exp (F z)) ≤ L :=
    (intervalIntegral.integral_mono_interval hu huv hvb
      (Eventually.of_forall (fun z => (exp_pos _).le)) hi).trans hm
  have hs := hi.mono_set' (show Ι u v ⊆ Ι a b by
    rw [uIoc_of_le huv, uIoc_of_le hab.le]
    exact Ioc_subset_Ioc hu hvb)
  have hb : (∫ _z in u..v, exp (F x) / 4) ≤ L := by
    refine (intervalIntegral.integral_mono_on huv intervalIntegrable_const hs ?_).trans hm'
    intro z hz
    let y := (z - (1 - θ) * x) / θ
    have hy : y ∈ Icc a b := by
      change (1 - θ) * x + θ * a ≤ z ∧ z ≤ (1 - θ) * x + θ * b at hz
      exact ⟨(le_div_iff₀ hθ).mpr (by linarith only [hz.1]),
        (div_le_iff₀ hθ).mpr (by linarith only [hz.2])⟩
    have hz' : (1 - θ) * x + θ * y = z := by
      dsimp only [y]
      rw [mul_div_cancel₀ _ hθ.ne']
      ring
    apply jacobian_near
    exact hz' ▸ contracted hc hl hx hy (hf y hy) hθ.le ht he.le hv
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show v - u = θ * (b - a) by dsimp [u,v]; ring] at hb
  rw [show F x / 50 = -49 / 50 * F x + F x by ring, exp_add]
  change (b - a) * (Y F x * exp (F x)) ≤ _
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left hb hd.le]

/-- Power 50 for the Jacobian. The bound L is the total image length. -/
theorem jacobian_power {a b C L : ℝ} (hab : a < b) (hl : b - a ≤ 1) (hc : 0 ≤ C)
    (F : ℝ → ℝ) (h : ∀ x ∈ Icc a b, 0 ≤ F x)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ F x)
    (hdd : ∀ x ∈ Icc a b, DifferentiableAt ℝ (deriv F) x)
    (hbound : ∀ x ∈ Icc a b, deriv (deriv F) x ≤ C + 93 / 100 * deriv F x ^ 2)
    (hm : (∫ x in a..b, exp (F x)) ≤ L) :
    ∀ x ∈ Icc a b, (b - a) ^ 50 * exp (F x) ≤ (4 * (1 + C) * L) ^ 50 := by
  have hv := tilt_convex F hc h hd hdd hbound
  have cf : ContinuousOn F (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  intro x hx
  have hb := contract_length hab hc hl hx h hv ((Real.continuous_exp.comp_continuousOn cf).intervalIntegrable_of_Icc hab.le) hm
  have hs := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hab.le) (exp_pos _).le) hb 50
  rwa [mul_pow, ← exp_natCast_mul, show (↑(50 : ℕ) : ℝ) * (F x / 50) = F x by norm_num; ring] at hs

end DeGregorio.Flat

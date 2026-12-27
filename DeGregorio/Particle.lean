module
public import DeGregorio.Weighted
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reverse particle time and the cosine correction in Section 3

Write e for physical time remaining, so e' = 1/J in the reverse variable r.
The frequency k = |m|/2 cancels the constant mean in the strain equation.
The proof uses the logarithmic derivative of √J cos (k e) directly.
-/

@[expose] public section
open Set Real
namespace DeGregorio.Flat

private noncomputable def slope (k : ℝ) (J q e : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(q r * cos (k * e r) + 2 * k * sin (k * e r)) / (2 * J r * cos (k * e r))

private theorem slope_identity {j c : ℝ} (hj : 0 < j) (hc : 0 < c)
    (k q s P w : ℝ) :
    ((-((-(q ^ 2 - w ^ 2 + 4 * k ^ 2 - 2 * P) / (2 * j)) * c +
      q * (-s * (k * (1 / j))) + (2 * k) * (c * (k * (1 / j)))) * (2 * j * c)
      - (-(q * c + 2 * k * s)) * (2 * (-q) * c + 2 * j * (-s * (k * (1 / j))))) /
       (2 * j * c) ^ 2) + (-(q * c + 2 * k * s) / (2 * j * c)) ^ 2 =
      -(P / j ^ 2) / 2 - w ^ 2 / (4 * j ^ 2) := by
  field_simp
  ring

private theorem slope_control (J q e : ℝ → ℝ) (k r P w : ℝ)
    (hk : 0 ≤ k) (he : 0 ≤ e r) (ht : k * e r ≤ 1) (hj : 0 < J r) (hq : 0 ≤ q r)
    (de : HasDerivAt e (1 / J r) r)
    (dj : HasDerivAt J (-q r) r)
    (dq : HasDerivAt q (-(q r ^ 2 - w ^ 2 + 4 * k ^ 2 - 2 * P) / (2 * J r)) r) :
    slope k J q e r ≤ 0 ∧ ∃ d, HasDerivAt (slope k J q e) d r ∧
        d + slope k J q e r ^ 2 ≤ -(P / J r ^ 2) / 2 := by
  have hke := mul_nonneg hk he
  have hc : 0 < cos (k * e r) :=
    cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩
  have hs := sin_nonneg_of_nonneg_of_le_pi hke (by linarith [pi_gt_three])
  have hden : 0 < 2 * J r * cos (k * e r) := by positivity
  have dθ := de.const_mul k
  have dN := ((dq.fun_mul dθ.cos).fun_add (dθ.sin.const_mul (2 * k))).neg
  have dD := (dj.const_mul 2).fun_mul dθ.cos
  constructor
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by
      exact add_nonneg (mul_nonneg hq hc.le) (mul_nonneg (by positivity) hs))) hden.le
  · refine ⟨_, dN.fun_div dD hden.ne', ?_⟩
    have h := slope_identity hj hc k (q r) (sin (k * e r)) P w
    exact h.le.trans (sub_le_self _ (by positivity))

/-- The weighted inequality on an expanding particle for arbitrary mean.
All derivatives in the hypotheses are taken in r, including the sign in J'.
Here k is half the absolute mean, ω the initial vorticity, and X is Pₓ. -/
theorem particle_curvature {Z ω k : ℝ} (hZ : 0 < Z) (hω : |ω * Z| ≤ 1 / 100)
    (hk : 0 ≤ k) (A a b L P X J q e : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r) (hAZ : A Z = 0)
    (ha : ∀ r ∈ Icc 0 Z, HasDerivAt a (X r / J r + ω * b r) r)
    (cb : ContinuousOn b (Icc 0 Z)) (cL : ContinuousOn L (Icc 0 Z))
    (hP : ∀ r ∈ Icc 0 Z, 0 ≤ P r) (hL : ∀ r ∈ Icc 0 Z, 0 ≤ L r)
    (hX : ∀ r ∈ Icc 0 Z, X r ^ 2 ≤ 2 / 3 * P r * L r)
    (he : ∀ r ∈ Icc 0 Z, 0 ≤ e r ∧ k * e r ≤ 1)
    (hj : ∀ r ∈ Icc 0 Z, 0 < J r) (hq : ∀ r ∈ Icc 0 Z, 0 ≤ q r)
    (de : ∀ r ∈ Icc 0 Z, HasDerivAt e (1 / J r) r)
    (dj : ∀ r ∈ Icc 0 Z, HasDerivAt J (-q r) r)
    (dq : ∀ r ∈ Icc 0 Z, HasDerivAt q
      (-(q r ^ 2 - (ω * J r) ^ 2 + 4 * k ^ 2 - 2 * P r) / (2 * J r)) r) :
    (∫ r in (0 : ℝ)..Z, r * a r ^ 2) / 2 ≤
      100 / 239 * A 0 ^ 2 + 500 / 717 * (∫ r in (0 : ℝ)..Z, r * L r) +
      (∫ r in (0 : ℝ)..Z, r * b r ^ 2) / 478 := by
  have h r hr := slope_control J q e k r (P r) (ω * J r) hk (he r hr).1
    (he r hr).2 (hj r hr) (hq r hr) (de r hr) (dj r hr) (dq r hr)
  refine weighted_curvature hZ hω A a b L (fun r => P r / J r ^ 2)
    (fun r => X r / J r) (slope k J q e) hA hAZ ha cb cL
    (fun r hr => div_nonneg (hP r hr) (sq_nonneg _)) hL ?_
    (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
  intro r hr
  have hjr := hj r hr
  rw [div_pow]
  calc
    _ ≤ (2 / 3 * P r * L r) / J r ^ 2 :=
      div_le_div_of_nonneg_right (hX r hr) (sq_nonneg _)
    _ = _ := by ring

end DeGregorio.Flat

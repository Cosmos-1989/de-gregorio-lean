module
public import DeGregorio.GroundState
public import DeGregorio.Radial

/-!
# The weighted curvature estimate (3.3)

Work in reverse particle time. The variables p and X are P/J² and Pₓ/J.
Combine the boundary flux from the ground state with the derivative of
r A a − A²/2 before integrating. This avoids dividing by a vanishing
pressure, energy, or initial vorticity.
-/

@[expose] public section
open Set MeasureTheory

namespace DeGregorio.Flat

private theorem flux_bound {r p L X v d : ℝ} (u a b ω : ℝ)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (hL : 0 ≤ L) (hX : X ^ 2 ≤ 2 / 3 * p * L)
    (hv : v ≤ 0) (hd : d + v ^ 2 ≤ -p / 2) :
    3 / 5 * (r * a ^ 2) - 5 / 6 * (r * L) - 1 / 400 * (r * b ^ 2) -
        (100 * ω ^ 2) * (r * u ^ 2) ≤
    (u + r * a) * a + r * u * (X + ω * b) - 1 / 2 * (2 * u * a) -
        2 / 5 * ((v + r * d) * u ^ 2 + r * v * (2 * u * a)) := by
  linarith only [mul_le_mul_of_nonneg_left (pressure_young hp hL hX u) hr,
    mul_nonneg hr (sq_nonneg (10 * ω * u + b / 20)),
    ground_inequality (u := u) (a := a) hr hv hd,
    mul_nonneg hr (sq_nonneg (a - u * v))]

private theorem close_weighted {ω Z U B D Q F : ℝ}
    (hω : |ω * Z| ≤ 1 / 100) (hn : 0 ≤ U) (hQ : Q ≤ Z ^ 2 / 4 * U)
    (h : 3 / 5 * U - 5 / 6 * D - 1 / 400 * B - 100 * ω ^ 2 * Q ≤ F ^ 2 / 2) :
    U / 2 ≤ 100 / 239 * F ^ 2 + 500 / 717 * D + B / 478 := by
  have hs : (ω * Z) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/100)]; exact hω)
  linarith only [h, mul_le_mul_of_nonneg_left hQ (sq_nonneg ω),
    mul_le_mul_of_nonneg_right hs hn]

/-- Equation (3.3) for the rescaled pressure variables. All inputs are
pointwise differential hypotheses and endpoint data. -/
theorem weighted_curvature {Z ω : ℝ} (hZ : 0 < Z) (hω : |ω * Z| ≤ 1 / 100)
    (A a b L p X V : ℝ → ℝ)
    (hA : ∀ r ∈ Icc 0 Z, HasDerivAt A (a r) r)
    (hAZ : A Z = 0)
    (ha : ∀ r ∈ Icc 0 Z, HasDerivAt a (X r + ω * b r) r)
    (cb : ContinuousOn b (Icc 0 Z)) (cL : ContinuousOn L (Icc 0 Z))
    (hp : ∀ r ∈ Icc 0 Z, 0 ≤ p r)
    (hL : ∀ r ∈ Icc 0 Z, 0 ≤ L r)
    (hX : ∀ r ∈ Icc 0 Z, X r ^ 2 ≤ 2 / 3 * p r * L r)
    (hn : ∀ r ∈ Icc 0 Z, V r ≤ 0)
    (hV : ∀ r ∈ Icc 0 Z, ∃ d, HasDerivAt V d r ∧ d + V r ^ 2 ≤ -p r / 2) :
    (∫ r in (0 : ℝ)..Z, r * a r ^ 2) / 2 ≤
      100 / 239 * A 0 ^ 2 + 500 / 717 * (∫ r in (0 : ℝ)..Z, r * L r) +
      (∫ r in (0 : ℝ)..Z, r * b r ^ 2) / 478 := by
  have ca : ContinuousOn a (Icc 0 Z) := fun x hx =>
    (ha x hx).continuousAt.continuousWithinAt
  have cU : ContinuousOn (fun r => r * a r ^ 2) (Icc 0 Z) := continuousOn_id.mul (ca.pow 2)
  have cB : ContinuousOn (fun r => r * b r ^ 2) (Icc 0 Z) := continuousOn_id.mul (cb.pow 2)
  have cD : ContinuousOn (fun r => r * L r) (Icc 0 Z) := continuousOn_id.mul cL
  have cQ : ContinuousOn (fun r => r * A r ^ 2) (Icc 0 Z) :=
    continuousOn_id.mul ((continuous_of_derivatives hA).pow 2)
  have iU := (cU.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (3 / 5)
  have iB := (cB.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (1 / 400)
  have iD := (cD.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (5 / 6)
  have iQ := (cQ.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (100 * ω ^ 2)
  apply close_weighted hω
    (intervalIntegral.integral_nonneg hZ.le (fun r hr => mul_nonneg hr.1 (sq_nonneg (a r))))
    (radial_poincare hZ A a hA ca hAZ)
  have h := integral_le_boundary hZ.le
    (g := fun r => r * A r * a r - 1 / 2 * A r ^ 2 - 2 / 5 * (r * V r * A r ^ 2))
    (f := fun r => 3 / 5 * (r * a r ^ 2) - 5 / 6 * (r * L r) - 1 / 400 * (r * b r ^ 2) -
      100 * ω ^ 2 * (r * A r ^ 2))
    ((((continuousOn_const.mul cU).sub (continuousOn_const.mul cD)).sub
      (continuousOn_const.mul cB)).sub (continuousOn_const.mul cQ)) (fun r hr => by
      obtain ⟨d, hd, he⟩ := hV r hr
      have h₁ := ((hasDerivAt_id' r).fun_mul (hA r hr)).fun_mul (ha r hr)
      have h₂ := ((hA r hr).fun_pow 2).const_mul (1 / 2)
      have h₃ := (((hasDerivAt_id' r).fun_mul hd).fun_mul ((hA r hr).fun_pow 2)).const_mul (2 / 5)
      refine ⟨_, (h₁.fun_sub h₂).fun_sub h₃, ?_⟩
      simpa using flux_bound (A r) (a r) (b r) ω hr.1 (hp r hr) (hL r hr) (hX r hr) (hn r hr) he)
  rw [intervalIntegral.integral_sub ((iU.sub iD).sub iB) iQ,
      intervalIntegral.integral_sub (iU.sub iD) iB,
      intervalIntegral.integral_sub iU iD, hAZ] at h
  simp only [intervalIntegral.integral_const_mul] at h
  linarith only [h]

end DeGregorio.Flat

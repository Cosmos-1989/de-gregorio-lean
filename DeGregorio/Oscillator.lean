module
public import DeGregorio.Particle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# From the weighted integral to a bound on the Schwarzian derivative

In reverse time the initial conditions are given at Z. Test the forced
oscillator against the homogeneous solution vanishing at zero. Deduct
r²/24 from the Wronskian before integration to absorb an initial forcing
bounded above by 1/100 and the linear boundary term at Z.
-/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace DeGregorio.Flat

def propagator (ω r : ℝ) := if ω = 0 then r else sin (|ω| * r) / |ω|

theorem propagator_deriv (ω r : ℝ) :
    HasDerivAt (propagator ω) (cos (|ω| * r)) r ∧
    HasDerivAt (fun x => cos (|ω| * x)) (-(ω ^ 2) * propagator ω r) r := by
  have d := (hasDerivAt_id' r).const_mul |ω|
  by_cases h : ω = 0
  · subst ω
    rw [show propagator 0 = fun x => x by funext x; simp [propagator]]
    simp only [abs_zero, zero_mul, cos_zero, zero_pow (by decide : 2 ≠ 0), neg_zero]
    exact ⟨hasDerivAt_id' r, hasDerivAt_const r 1⟩
  · have hw := abs_pos.mpr h
    unfold propagator
    simp only [h, ite_false]
    constructor
    · convert d.sin.div_const |ω| using 1
      field_simp
    · convert d.cos using 1
      field_simp
      rw [sq_abs]

theorem propagator_bounds {ω Z r : ℝ} (h : |ω * Z| ≤ 1 / 100) (hr : r ∈ Icc 0 Z) :
    99 / 100 * r ≤ propagator ω r ∧ propagator ω r ≤ r := by
  unfold propagator
  split
  · constructor <;> linarith [hr.1]
  · rename_i hn
    have hw := abs_pos.mpr hn
    have hx := mul_nonneg hw.le hr.1
    rw [abs_mul, abs_of_nonneg (hr.1.trans hr.2)] at h
    have hx' : |ω| * r ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hr.2 hw.le).trans h
    have hs := pow_le_pow_left₀ hx hx' 2
    rw [le_div_iff₀ hw, div_le_iff₀ hw, mul_comm r]
    exact ⟨by linarith only [sin_ge_sub_cube hx, mul_le_mul_of_nonneg_right hs hx, hx],
      sin_le hx⟩

private theorem residual {r v L δ : ℝ} (a b : ℝ) (hr : 0 ≤ r)
    (h₁ : 99 / 100 * r ≤ v) (h₂ : v ≤ r) (hL : 1 / 3 ≤ L) (hδ : δ ≤ 1 / 100) :
    500 / 717 * (r * L) + 1 / 478 * (r * b ^ 2) - 1 / 2 * (r * a ^ 2) ≤
      -v * (a ^ 2 / 2 - b ^ 2 - L + δ) - r / 12 := by
  have hv : 0 ≤ v := by linarith
  linarith only [hr, h₂, mul_le_mul_of_nonneg_right h₁ (sq_nonneg b),
    mul_le_mul_of_nonneg_right h₁ (by linarith : 0 ≤ L), mul_le_mul_of_nonneg_left hL hr,
    mul_le_mul_of_nonneg_left hδ hv, mul_le_mul_of_nonneg_right h₂ (sq_nonneg a),
    mul_nonneg hr (sq_nonneg b)]

/-- The bound is uniform in Z. The upper bound on δ is only one-sided.
The lower bound for L follows from pressure curvature when q ≥ 1. -/
theorem schwarzian {Z ω δ F : ℝ} (hZ : 0 < Z) (hω : |ω * Z| ≤ 1 / 100)
    (hδ : δ ≤ 1 / 100) (a b L S D : ℝ → ℝ)
    (ca : ContinuousOn a (Icc 0 Z)) (cb : ContinuousOn b (Icc 0 Z))
    (cL : ContinuousOn L (Icc 0 Z)) (hL : ∀ r ∈ Icc 0 Z, 1 / 3 ≤ L r)
    (hS : ∀ r ∈ Icc 0 Z, HasDerivAt S (D r) r) (hz : S Z = 0)
    (hD : ∀ r ∈ Icc 0 Z, HasDerivAt D
      (a r ^ 2 / 2 - b r ^ 2 - L r + δ - ω ^ 2 * S r) r)
    (hU : (∫ r in (0 : ℝ)..Z, r * a r ^ 2) / 2 ≤
      100 / 239 * F ^ 2 + 500 / 717 * (∫ r in (0 : ℝ)..Z, r * L r) +
      (∫ r in (0 : ℝ)..Z, r * b r ^ 2) / 478) :
    S 0 ≤ 6 * D Z ^ 2 + 100 / 239 * F ^ 2 := by
  have cU : ContinuousOn (fun r => r * a r ^ 2) (Icc 0 Z) := continuousOn_id.mul (ca.pow 2)
  have cB : ContinuousOn (fun r => r * b r ^ 2) (Icc 0 Z) := continuousOn_id.mul (cb.pow 2)
  have cD : ContinuousOn (fun r => r * L r) (Icc 0 Z) := continuousOn_id.mul cL
  have iU := (cU.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (1 / 2)
  have iB := (cB.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (1 / 478)
  have iD := (cD.intervalIntegrable_of_Icc (μ := volume) hZ.le).const_mul (500 / 717)
  have h := integral_le_boundary hZ.le
    (g := fun r => cos (|ω| * r) * S r - propagator ω r * D r - r ^ 2 / 24)
    (f := fun r => 500 / 717 * (r * L r) + 1 / 478 * (r * b r ^ 2) - 1 / 2 * (r * a r ^ 2))
    (((continuousOn_const.mul cD).add (continuousOn_const.mul cB)).sub (continuousOn_const.mul cU))
    (fun r hr => by
      obtain ⟨dK, dC⟩ := propagator_deriv ω r
      obtain ⟨h₁,h₂⟩ := propagator_bounds hω hr
      refine ⟨_, (((dC.fun_mul (hS r hr)).fun_sub
        (dK.fun_mul (hD r hr))).fun_sub (((hasDerivAt_id' r).fun_pow 2).div_const 24)), ?_⟩
      linarith only [residual (a r) (b r) hr.1 h₁ h₂ (hL r hr) hδ])
  rw [intervalIntegral.integral_sub (iD.add iB) iU, intervalIntegral.integral_add iD iB,
    hz, show propagator ω 0 = 0 by simp [propagator]] at h
  simp only [intervalIntegral.integral_const_mul, mul_zero, cos_zero] at h
  obtain ⟨h₁,h₂⟩ := propagator_bounds hω (right_mem_Icc.mpr hZ.le)
  have hs := pow_le_pow_left₀ (by linarith : 0 ≤ propagator ω Z) h₂ 2
  linarith only [h, hU, hs, sq_nonneg (propagator ω Z + 12 * D Z)]

end DeGregorio.Flat

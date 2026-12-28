module
public import DeGregorio.SmoothLimit
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # A two-variable derivative from continuous secant coefficients -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics
open Galerkin

open scoped ContDiff NNReal

theorem joint_derivative {Y A B : Plane → ℝ} (p : Plane) (ha : Continuous A)
    (hb : Continuous B)
    (h : ∀ z, Y z - Y p = A z * (z.1-p.1) + B z * (z.2-p.2)) :
    HasFDerivAt Y (grad (A p) (B p)) p := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  have hd {f : Plane → ℝ} (hf : Continuous f) :
      ∀ᶠ z in 𝓝 p, |f z - f p| < c/2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hf.tendsto p) (c/2) (by positivity)
  filter_upwards [hd ha,hd hb] with z ea eb
  have h₁ : |z.1-p.1| ≤ ‖z-p‖ := by
    rw [Prod.norm_def,Prod.fst_sub,Real.norm_eq_abs]
    exact le_max_left _ _
  have h₂ : |z.2-p.2| ≤ ‖z-p‖ := by
    rw [Prod.norm_def,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
    exact le_max_right _ _
  rw [Real.norm_eq_abs,h z,grad_apply,Prod.fst_sub,Prod.snd_sub,
    show A z * (z.1-p.1) + B z * (z.2-p.2) -
        (A p*(z.1-p.1) + B p*(z.2-p.2)) =
      (A z-A p)*(z.1-p.1) + (B z-B p)*(z.2-p.2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul ea.le h₁ (abs_nonneg _) (half_pos hc).le,
    mul_le_mul eb.le h₂ (abs_nonneg _) (half_pos hc).le]

theorem average_continuous {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : H × ℝ → ℝ} (h : Continuous f) (a b : ℝ) :
    Continuous (fun x => ∫ t in a..b, f (x,t)) := by
  have d : ContDiff ℝ (↑(0:ℕ∞)) f := by simpa using h
  exact (d.parametric_intervalIntegral (μ:=volume) (a:=a) (b:=b)).continuous

theorem increment {f g : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (g s) s)
    (hc : Continuous g) (x y : ℝ) :
    f y - f x = (∫ r in (0:ℝ)..1, g (x + r*(y-x))) * (y-x) := by
  have c : Continuous (fun r : ℝ => g (x + r*(y-x))) := by fun_prop
  rw [← intervalIntegral.integral_mul_const]
  symm
  convert intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun r => f (x+r*(y-x)))
    (f':=fun r => g (x+r*(y-x))*(y-x)) (a:=0) (b:=1) (fun r _ => by
      simpa using! (hd _).comp r (((hasDerivAt_id' r).mul_const (y-x)).const_add x))
    ((c.mul continuous_const).intervalIntegrable _ _) using 1
  simp

end DeGregorio.Characteristics

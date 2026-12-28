module
public import DeGregorio.JointDerivative
public import DeGregorio.ContinuousMotion

/-! # An exact finite difference formula for the label -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics

open scoped ContDiff NNReal

theorem integrating {f q : ℝ → ℝ} (hq : Continuous q)
    (hd : ∀ t, HasDerivAt f (q t * f t) t) (s : ℝ) :
    f s = f 0 * exp (∫ t in (0:ℝ)..s, q t) := by
  let Q := fun t => ∫ r in (0:ℝ)..t, q r
  have d (t : ℝ) : HasDerivAt (fun r => f r * exp (-Q r)) 0 t := by
    have dQ : HasDerivAt Q (q t) t := intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable 0 t) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt
    convert (hd t).fun_mul dQ.fun_neg.exp using 1
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s 0
  rw [show Q 0 = 0 by simp [Q],neg_zero,exp_zero,mul_one,exp_neg,← div_eq_mul_inv] at e
  exact (div_eq_iff (exp_pos _).ne').mp e

def chord (u Y : Field) (a t b : ℝ) :=
  ∫ r in (0:ℝ)..1, dx u t (Y t a + r*(Y t b-Y t a))

def expansion (u Y : Field) (a t b : ℝ) := exp (∫ s in (0:ℝ)..t, chord u Y a s b)

def jac (u Y : Field) (t a : ℝ) := exp (∫ s in (0:ℝ)..t, dx u s (Y s a))

namespace Motion
variable {u Y : Field} (h : Motion u Y) (hu : Smooth u)
include h hu

theorem chord_cont (a : ℝ) : Continuous (Function.uncurry (chord u Y a)) := by
  let g := fun p : (ℝ × ℝ) × ℝ =>
    dx u p.1.1 (Y p.1.1 a + p.2 * (Y p.1.1 p.1.2 - Y p.1.1 a))
  have c : Continuous g := by
    have d := ContDiff.continuous hu.space_smooth
    have e := h.continuous
    have v : Continuous (fun p : (ℝ × ℝ) × ℝ => Y p.1.1 a) :=
      e.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const)
    have w : Continuous (fun p : (ℝ × ℝ) × ℝ => Y p.1.1 p.1.2) :=
      e.comp continuous_fst
    exact d.comp ((continuous_fst.comp continuous_fst).prodMk
      (v.add (continuous_snd.mul (w.sub v))))
  exact average_continuous c 0 1

theorem expansion_cont (a t : ℝ) : Continuous (expansion u Y a t) := by
  have e : Continuous (fun p : ℝ × ℝ => chord u Y a p.2 p.1) :=
    (h.chord_cont hu a).comp continuous_swap
  exact (average_continuous e 0 t).rexp

theorem separated (t a b : ℝ) : Y t b - Y t a = expansion u Y a t b * (b-a) := by
  have hc : Continuous (fun s => chord u Y a s b) :=
    (h.chord_cont hu a).comp (continuous_id.prodMk continuous_const)
  have d (s : ℝ) : HasDerivAt (fun r => Y r b - Y r a)
      (chord u Y a s b * (Y s b - Y s a)) s := by
    have v := (h.equation s b).fun_sub (h.equation s a)
    rw [increment (hu.space_deriv s) (hu.space_smooth.space s).continuous] at v
    exact v
  rw [integrating hc d t,h.initial,h.initial,mul_comm]
  rfl

end Motion

theorem diagonal (u Y : Field) (a t : ℝ) : expansion u Y a t a = jac u Y t a := by
  simp [expansion,chord,jac]

end DeGregorio.Characteristics

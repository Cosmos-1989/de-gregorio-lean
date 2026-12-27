module
public import DeGregorio.TimeIntegral

/-!
# Correlations of two periodic densities

The derivative in the separation differentiates only the second entry.
Periodicity moves this derivative to the first entry at the cost of a
minus sign.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace DeGregorio.Flux

def row (p n : ℝ → ℝ) (r : ℝ) := ∫ x in (0 : ℝ)..2*π, p x * n (x+r)

def edge (p n u : ℝ → ℝ) (r : ℝ) := row p (u*n) r - row (u*p) n r

def Joint {X : Type*} [TopologicalSpace X] (v : X → ℝ → ℝ) :=
  Continuous (Function.uncurry v)

namespace Joint
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {v w : X → ℝ → ℝ}

theorem at_arg (h : Joint v) {s : Y → X} {y : Y → ℝ} (hs : Continuous s) (hy : Continuous y) :
    Continuous (fun z => v (s z) (y z)) :=
  Continuous.comp h (hs.prodMk hy)

theorem slice (h : Joint v) (x : X) : Continuous (v x) :=
  h.at_arg continuous_const continuous_id

theorem shift (h : Joint v) {t : Y → X} (ht : Continuous t) :
    Joint (fun y => v (t y)) :=
  h.at_arg (ht.comp continuous_fst) continuous_snd

theorem times (hv : Joint v) (hw : Joint w) : Joint (fun z => v z * w z) :=
  Continuous.mul hv hw

theorem row_cont (hv : Joint v) (hw : Joint w) {r : X → ℝ} (hr : Continuous r) :
    Continuous (fun z => row (v z) (w z) (r z)) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact Continuous.mul hv (hw.at_arg continuous_fst (continuous_snd.add (hr.comp continuous_fst)))

theorem edge_cont {u : X → ℝ → ℝ} (hv : Joint v) (hw : Joint w) (hu : Joint u)
    {r : X → ℝ} (hr : Continuous r) : Continuous (fun z => edge (v z) (w z) (u z) (r z)) :=
  (hv.row_cont (hu.times hw) hr).sub ((hu.times hv).row_cont hw hr)

end Joint

theorem sm_joint {v : Field} (h : Smooth v) : Joint v := ContDiff.continuous h

theorem row_cont_in {p n : ℝ → ℝ} (hp : Continuous p) (hn : Continuous n) (r : ℝ) :
    Continuous (fun x => p x * n (x+r)) :=
  hp.mul (hn.comp (continuous_id.add continuous_const))

theorem row_add_left {p n w : ℝ → ℝ} (hp : Continuous p) (hn : Continuous n) (hw : Continuous w)
    (r : ℝ) : row (p+w) n r = row p n r + row w n r := by
  simp only [row, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add ((row_cont_in hp hn r).intervalIntegrable _ _)
    ((row_cont_in hw hn r).intervalIntegrable _ _)

theorem row_add_right {p n w : ℝ → ℝ} (hp : Continuous p) (hn : Continuous n) (hw : Continuous w)
    (r : ℝ) : row p (n+w) r = row p n r + row p w r := by
  simp only [row, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add ((row_cont_in hp hn r).intervalIntegrable _ _)
    ((row_cont_in hp hw r).intervalIntegrable _ _)

theorem row_parts {p n : ℝ → ℝ} (hp : SmoothDatum p) (hn : SmoothDatum n) (r : ℝ) :
    row (deriv p) n r + row p (deriv n) r = 0 := by
  have hd (x : ℝ) := ((contDiff_infty_iff_deriv.mp hp.1).1 x).hasDerivAt.fun_mul
    (HasDerivAt.comp_add_const x r ((contDiff_infty_iff_deriv.mp hn.1).1 (x+r)).hasDerivAt)
  have hi := (row_cont_in hp.derivative.1.continuous hn.1.continuous r).intervalIntegrable
    (μ := volume) 0 (2*π)
  have hj := (row_cont_in hp.1.continuous hn.derivative.1.continuous r).intervalIntegrable
    (μ := volume) 0 (2*π)
  rw [row,row, ← intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.add hj)]
  simp only [zero_add, add_comm (2*π) r, hn.2 r, show p (2*π) = p 0 by
    simpa using hp.2 0, sub_self]

theorem row_time {p n : Field} (hp : Smooth p) (hn : Smooth n) (t r : ℝ) :
    HasDerivAt (fun s => row (p s) (n s) r)
      (row (dt p t) (n t) r + row (p t) (dt n t) r) t := by
  have hh {v w : Field} (hv : Smooth v) (hw : Smooth w) :
      Continuous (fun z : ℝ × ℝ => v z.1 z.2 * w z.1 (z.2+r)) :=
    Continuous.mul (sm_joint hv) ((sm_joint hw).at_arg continuous_fst
      (continuous_snd.add continuous_const))
  have hi := row_cont_in ((hp.time_smooth.space t).continuous) (hn.space t).continuous r
  have hj := row_cont_in (hp.space t).continuous (hn.time_smooth.space t).continuous r
  unfold row
  rw [← intervalIntegral.integral_add
    (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  exact differentiate_period (f := fun s x => p s x * n s (x+r))
    (g := fun s x => dt p s x * n s (x+r) + p s x * dt n s (x+r))
    (hh hp hn) ((hh hp.time_smooth hn).add (hh hp hn.time_smooth))
    (fun s x => (hp.time_deriv s x).fun_mul (hn.time_deriv s (x+r))) t

theorem row_separation {p n : ℝ → ℝ} (hp : Continuous p) (hn : SmoothDatum n) (r : ℝ) :
    HasDerivAt (row p n) (row p (deriv n) r) r := by
  have hc {v : ℝ → ℝ} (hv : Continuous v) :
      Continuous (fun z : ℝ × ℝ => p z.2 * v (z.2+z.1)) := by fun_prop
  exact differentiate_period (f := fun s x => p x * n (x+s))
    (g := fun s x => p x * deriv n (x+s)) (hc hn.1.continuous) (hc hn.derivative.1.continuous)
    (fun s x => (HasDerivAt.comp_const_add x s
      ((contDiff_infty_iff_deriv.mp hn.1).1 (x+s)).hasDerivAt).const_mul (p x)) r

end DeGregorio.Flux

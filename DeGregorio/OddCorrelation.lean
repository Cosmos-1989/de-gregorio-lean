module
public import DeGregorio.PairMass
public import DeGregorio.IntegralParam

/-!
# Odd correlation of the two orders of a pair

Keep the absolute value on the untranslated factor. Differentiation
then only sees a smooth function. Periodicity identifies the odd
part with the difference of the two directed masses.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

def oddCorr (f g : ℝ → ℝ) (r : ℝ) :=
  ∫ x in (0:ℝ)..2*π, |f x| * (g (x+r) - g (x-r))

def evenCorr (f g : ℝ → ℝ) (r : ℝ) :=
  ∫ x in (0:ℝ)..2*π, |f x| * (g (x+r) + g (x-r))

def imbalance (f : ℝ → ℝ) (r : ℝ) := Flux.mass (-f) r - Flux.mass f r

theorem pair_algebra (a b : ℝ) :
    |a| * b - |b| * a = 2 * (max (-a) 0 * max b 0 - max a 0 * max (-b) 0) := by
  rcases le_total a 0 with h|h <;> rcases le_total b 0 with k|k <;>
    simp [abs_of_nonpos,abs_of_nonneg,h,k] <;> ring

variable {f g : ℝ → ℝ}

theorem translate (hp : Function.Periodic f (2*π)) (r : ℝ) :
    (∫ x in (0:ℝ)..2*π, |f x| * f (x-r)) = ∫ x in (0:ℝ)..2*π, |f (x+r)| * f x := by
  let F := fun x => |f (x+r)| * f x
  have hv : Function.Periodic F (2*π) := by
    intro x
    unfold F
    rw [add_right_comm x (2*π) r,hp,hp]
  have hi := hv.intervalIntegral_add_eq (0-r) 0
  rw [zero_add,show 0-r+2*π = 2*π-r by ring,← intervalIntegral.integral_comp_sub_right] at hi
  simpa only [F,sub_add_cancel] using hi

theorem correlation_eq (hf : SmoothDatum f) (r : ℝ) :
    oddCorr f f r = 2 * imbalance f r := by
  have hc := hf.1.continuous
  have hi : Continuous (fun x => |f x| * f (x+r)) := by fun_prop
  have hj : Continuous (fun x => |f x| * f (x-r)) := by fun_prop
  have hk : Continuous (fun x => |f (x+r)| * f x) := by fun_prop
  rw [oddCorr,imbalance,Flux.mass,Flux.mass,
    ← intervalIntegral.integral_sub ((Flux.pair_cont hc.neg r).intervalIntegrable _ _)
      ((Flux.pair_cont hc r).intervalIntegrable _ _),← intervalIntegral.integral_const_mul]
  simp_rw [mul_sub (|f _|)]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _),
    translate hf.2,← intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
    (hk.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Flux.pair,Pi.neg_apply,neg_neg]
  exact pair_algebra _ _

theorem odd_deriv (hf : Continuous f) (hg : SmoothDatum g) (r : ℝ) :
    HasDerivAt (oddCorr f g) (evenCorr f (deriv g) r) r := by
  have h₀ := hg.1.continuous
  have h₁ := hg.derivative.1.continuous
  refine differentiate_interval two_pi_pos.le
    (f := fun t x => |f x| * (g (x+t)-g (x-t)))
    (g := fun t x => |f x| * (deriv g (x+t)+deriv g (x-t)))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ r
  intro t x
  have hd := hg.1.differentiable (by simp)
  have hi := (hd (x+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)
  have hj := (hd (x-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub x)
  simpa only [Function.comp_def,mul_one,mul_neg_one,sub_neg_eq_add] using
    (hi.fun_sub hj).const_mul |f x|

theorem even_deriv (hf : Continuous f) (hg : SmoothDatum g) (r : ℝ) :
    HasDerivAt (evenCorr f g) (oddCorr f (deriv g) r) r := by
  have h₀ := hg.1.continuous
  have h₁ := hg.derivative.1.continuous
  refine differentiate_interval two_pi_pos.le
    (f := fun t x => |f x| * (g (x+t)+g (x-t)))
    (g := fun t x => |f x| * (deriv g (x+t)-deriv g (x-t)))
    (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop) ?_ r
  intro t x
  have hd := hg.1.differentiable (by simp)
  have hi := (hd (x+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add x)
  have hj := (hd (x-t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub x)
  simpa only [Function.comp_def,mul_one,mul_neg_one,sub_eq_add_neg] using
    (hi.fun_add hj).const_mul |f x|

end DeGregorio.Fisher

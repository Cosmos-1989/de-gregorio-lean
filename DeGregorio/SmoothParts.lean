module
public import DeGregorio.Fields
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A regularization of the positive part adapted to transport

The defect in homogeneity is at most half the smoothing scale. It
extends jointly continuously across the origin of scale and value.
Thus no time or space derivative of the nonsmooth positive part
will be needed.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
open scoped ContDiff
namespace DeGregorio.Flux

def soft (d x : ℝ) := (x + √(x^2 + d^2))/2
def loss (d x : ℝ) := d^2 / (2 * √(x^2 + d^2))
def softField (v : Field) (d : ℝ) : Field := fun t x => soft d (v t x)
def adv (u p : Field) : Field := fun t x => material u p t x + dx u t x * p t x
def softAdv (v u : Field) (d : ℝ) : Field := fun t x =>
  dx u t x * (2 * soft d (v t x) - loss d (v t x))

theorem soft_zero (x : ℝ) : soft 0 x = max x 0 := by
  simp only [soft, zero_pow (by decide : 2 ≠ 0), add_zero, sqrt_sq_eq_abs]
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, abs_of_nonpos h]
    ring
  rw [max_eq_left h, abs_of_nonneg h]
  ring

theorem loss_zero (x : ℝ) : loss 0 x = 0 := by simp [loss]

theorem loss_bound (d x : ℝ) : |loss d x| ≤ |d|/2 := by
  by_cases hd : d = 0
  · simp [hd,loss_zero]
  have hm : |d| ≤ √(x^2 + d^2) := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg x))
  have hh := (abs_pos.mpr hd).trans_le hm
  rw [loss, abs_of_nonneg (by positivity : 0 ≤ d^2 / (2*√(x^2+d^2))),
    div_le_iff₀ (mul_pos (by norm_num) hh)]
  nlinarith only [sq_abs d, mul_le_mul_of_nonneg_left hm (abs_nonneg d)]

theorem continuous_loss : Continuous (Function.uncurry loss) := by
  apply continuous_iff_continuousAt.2
  rintro ⟨d,x⟩
  by_cases hd : d = 0
  · subst d
    unfold ContinuousAt
    rw [Function.uncurry_apply_pair, loss_zero]
    have hc : Continuous (fun z : ℝ × ℝ => |z.1|/2) := by fun_prop
    exact squeeze_zero_norm (a := fun z : ℝ × ℝ => |z.1|/2) (fun z => by rw [norm_eq_abs]; exact loss_bound _ _)
      (by simpa using hc.tendsto (0,x))
  have hm : 0 < x^2 + d^2 := by positivity
  unfold Function.uncurry loss
  exact (continuous_fst.pow 2).continuousAt.div₀
    (by fun_prop) (by change 2 * √(x^2+d^2) ≠ 0; positivity)

theorem continuous_soft : Continuous (Function.uncurry soft) := by
  unfold Function.uncurry soft
  fun_prop

theorem smooth_soft {d : ℝ} (hd : 0 < d) : ContDiff ℝ ∞ (soft d) := by
  exact (contDiff_id.add (((contDiff_id.pow 2).add contDiff_const).sqrt
    (fun x => by change x^2+d^2 ≠ 0; positivity))).div_const 2

theorem soft_deriv {d : ℝ} (hd : 0 < d) (x : ℝ) :
    HasDerivAt (soft d) ((1 + 2*x/(2*√(x^2+d^2)))/2) x := by
  have hm : x^2 + d^2 ≠ 0 := by positivity
  simpa [soft] using! ((hasDerivAt_id' x).fun_add ((((hasDerivAt_id' x).pow 2).add_const (d^2)).sqrt
    hm)).div_const 2

theorem soft_periodic {v : Field} (hp : Periodic v) (d : ℝ) : Periodic (softField v d) :=
  fun t x => congrArg (soft d) (hp t x)

theorem soft_smooth {v : Field} (h : Smooth v) {d : ℝ} (hd : 0 < d) :
    Smooth (softField v d) :=
  ContDiff.comp (smooth_soft hd) h

theorem adv_soft {v u : Field} {t d : ℝ} (hv : Smooth v) (hd : 0 < d)
    (he : ∀ x, material u v t x = dx u t x * v t x) :
    adv u (softField v d) t = softAdv v u d t := by
  funext x
  have h := soft_deriv hd (v t x)
  have ht := (h.comp t (hv.time_deriv t x)).deriv
  have hs := (h.comp x (hv.space_deriv t x)).deriv
  let c := (1 + 2*v t x/(2*√(v t x ^ 2 + d^2)))/2
  have hm : material u (softField v d) t x = c * material u v t x := by
    change deriv (soft d ∘ (fun s => v s x)) t + u t x * deriv (soft d ∘ v t) x = _
    rw [ht,hs]
    unfold material c
    ring
  rw [adv, hm, he, softAdv, softField]
  have hr : 0 < √(v t x ^ 2 + d^2) := by positivity
  have hk := Real.sq_sqrt (show 0 ≤ v t x ^ 2 + d^2 by positivity)
  unfold c soft loss
  field_simp
  linear_combination -dx u t x * hk

end DeGregorio.Flux

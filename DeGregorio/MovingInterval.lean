module
public import DeGregorio.PhysicalSchwarz
public import DeGregorio.Lift
public import DeGregorio.Variation

/-!
# Expansion and variation on a moving arc

Keep the bootstrap assumptions separate from the three inequalities at
time zero. No constant in the conclusion uses a norm at positive times.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio.Flat
open Flow

def stretchCost (C : ℝ) := (4 * (1 + C) * (2 * π)) ^ 50
def variationCost (C : ℝ) := 4 * (1 + 2 * C) * (4 * (1 + C) * (2 * π)) ^ 99

structure Window (w u X : Field) (a b T : ℝ) : Prop extends RegularFlow w u X T where
  pos : a < b
  size : b - a ≤ 1
  short : T ≤ horizon (Fourier.mean (w 0))
  large : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, threshold (Fourier.mean (w 0)) ≤ dx u t (X t x)
  small : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, |w t (X t x)| ≤ 1

structure Initial (w u : Field) (a b C : ℝ) : Prop where
  nonneg : 0 ≤ C
  curvature : ∀ x ∈ Icc a b, 6 * dx (dx (dx u)) 0 x ^ 2 ≤ C
  forcing : ∀ x ∈ Icc a b, Flow.forcing w x ≤ 1 / 100

namespace Window
variable {w u X : Field} {a b T C : ℝ} (h : Window w u X a b T)
include h

theorem restrict {s : ℝ} (hs : s ∈ Icc 0 T) : Window w u X a b s :=
  ⟨h.shrink hs, h.pos, h.size, hs.2.trans h.short,
    fun t ht => h.large t (Icc_subset_Icc_right hs.2 ht),
    fun t ht => h.small t (Icc_subset_Icc_right hs.2 ht)⟩

theorem strain {t x : ℝ} (ht : t ∈ Icc 0 T) (hx : x ∈ Icc a b) : 1 ≤ dx u t (X t x) :=
  (threshold_bound _).trans (h.large t ht x hx)

theorem log_nonneg (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ logJac X T x := by
  rw [logJac, h.jac_exp, log_exp]
  exact intervalIntegral.integral_nonneg h.time fun t ht => zero_le_one.trans (h.strain ht hx)

theorem jac_ge (x : ℝ) (hx : x ∈ Icc a b) : 1 ≤ dx X T x := by
  simpa only [logJac, Real.exp_log (h.jac_pos x)] using
    Real.one_le_exp_iff.mpr (h.log_nonneg x hx)

theorem differential (hi : Initial w u a b C) (x : ℝ) (hx : x ∈ Icc a b) :
    deriv (deriv (logJac X T)) x ≤ C + 93 / 100 * deriv (logJac X T) x ^ 2 := by
  have hs := h.schwarz_bound h.short x (hi.forcing x hx) (fun _ ht => h.strain ht hx)
    (fun _ ht => h.small _ ht x hx)
  rw [schwarz] at hs
  rw [(h.log_second x).deriv, (h.log_deriv x).deriv]
  linarith only [hs, hi.curvature x hx, sq_nonneg (grad X T x)]

theorem image : (∫ x in a..b, exp (logJac X T x)) ≤ 2 * π := by
  simp_rw [logJac, exp_log (h.jac_pos _)]
  exact h.image_bound (h.size.trans (by linarith [Real.pi_gt_three]))

theorem expansion (hi : Initial w u a b C) (x : ℝ) (hx : x ∈ Icc a b) :
    (b - a) ^ 50 * dx X T x ≤ stretchCost C := by
  have he := jacobian_power h.pos h.size hi.nonneg (logJac X T) h.log_nonneg
    (fun y _ => (h.log_deriv y).differentiableAt)
    (fun y _ => (h.log_second y).differentiableAt) (h.differential hi) h.image x hx
  rwa [logJac, exp_log (h.jac_pos x)] at he

theorem variation (hi : Initial w u a b C) :
    (b - a) ^ 99 * (∫ x in a..b, |dx (dx X) T x|) ≤ variationCost C := by
  have he := jacobian_variation h.pos h.size hi.nonneg (logJac X T) h.log_nonneg
    (fun y _ => (h.log_deriv y).differentiableAt)
    (fun y _ => (h.log_second y).differentiableAt) (h.differential hi) h.image
  rw [show (fun y => exp (logJac X T y)) = dx X T from funext fun y => exp_log (h.jac_pos y)] at he
  exact he

theorem improved (hi : Initial w u a b C) {M x : ℝ} (hm : 0 ≤ M) (hx : x ∈ Icc a b)
    (hw : |w 0 x| ≤ M * (b - a) ^ 300) :
    |w T (X T x)| ≤ M * stretchCost C * (b - a) ^ 250 := by
  have hl := sub_pos.mpr h.pos
  rw [h.advect, abs_mul, abs_of_pos (h.jac_pos x)]
  calc
    _ ≤ M * (b - a) ^ 300 * dx X T x := mul_le_mul_of_nonneg_right hw (h.jac_pos x).le
    _ = M * ((b - a) ^ 50 * dx X T x) * (b - a) ^ 250 := by
      rw [show 300 = 50 + 250 by decide, pow_add]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.expansion hi x hx) hm)
      (by positivity)

end Window
end DeGregorio.Flat

module
public import DeGregorio.MixedTransfer

/-!
# Bounding an absolute derivative by its density in a mixed integral

For the first power W of the kernel, the adjoint of ∂ + 3/2 sends
W to W times one plus a nonnegative fraction. This controls the
primitive term without differentiating the other factor. The
absolute derivative costs at most 5/2 on each of the two sides.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Mixed

def charge (h x y : ℝ) := base h x y * (1 + share h y x)

variable {h : ℝ} {f g Z : ℝ → ℝ}

theorem charge_control (hh : 0 ≤ h) : Controlled (charge h) :=
  (base_control hh).mul ((Controlled.const 1).add (share_control hh).flip)

theorem charge_deriv (hh : 0 ≤ h) (x y : ℝ) :
    HasDerivAt (base h x) (3/2 * base h x y - charge h x y) y := by
  refine (base_right hh x y).congr_deriv ?_
  unfold center charge
  ring

theorem base_pos (hh : 0 ≤ h) (x y : ℝ) : 0 < base h x y :=
  W_pos (exp_pos x) (exp_pos y) hh

theorem base_pair_symm (F G : ℝ → ℝ) (h : ℝ) :
    pairing F G (base h) = pairing G F (base h) := by
  rw [← pair_flip F G]
  congr 1
  funext x y
  simp only [base,W,mul_comm (exp y) (exp x),add_comm (exp y) (exp x)]

theorem input_nonneg (hf : ∀ r, 0 < r → 0 ≤ f r) (t : ℝ) :
    0 ≤ Ray.transformed (3/2) f t :=
  mul_nonneg (exp_pos _).le (hf _ (exp_pos _))

theorem density_dominates (hh : 0 ≤ h) (hz : Integrable Z) (hZ : ∀ t, 0 ≤ Z t)
    (hf : Ray.Admissible (3/2) f) (hF : ∀ r, 0 < r → 0 ≤ f r) :
    pairing Z (Ray.profile (3/2) f) (base h) ≤
      pairing Z (Ray.transformed (3/2) f) (base h) := by
  rw [pair_move (density_drive hf) (base_control hh) (charge_control hh) (charge_deriv hh) hz]
  refine pairing_mono hz hf.primitive.integrable hZ (profile_nonneg hF)
    (base_control hh) (charge_control hh) (fun x y => ?_)
  have hs : 0 ≤ share h y x := by unfold share; positivity
  exact le_mul_of_one_le_right (base_pos hh x y).le (le_add_of_nonneg_right hs)

theorem one_cost (hh : 0 ≤ h) (hz : Integrable Z) (hZ : ∀ t, 0 ≤ Z t)
    (hf : Ray.Admissible (3/2) f) (hF : ∀ r, 0 < r → 0 ≤ f r) :
    pairing Z (fun t => |Ray.gradient (3/2) f t|) (base h) ≤
      5/2 * pairing Z (Ray.transformed (3/2) f) (base h) := by
  have b := base_control hh
  have hi := b.integral hz hf.value.integrable
  have hj := b.integral hz hf.primitive.integrable
  have hk := b.integral hz hf.derivative.integrable.abs
  have he := density_dominates hh hz hZ hf hF
  unfold pairing at he ⊢
  refine (integral_mono hk (hi.add (hj.const_mul (3/2))) (fun z => ?_)).trans ?_
  · simp only [Pi.add_apply,tensor,Ray.gradient]
    have hv := input_nonneg hF z.2
    have hp := profile_nonneg hF z.2
    have hb := abs_sub (Ray.transformed (3/2) f z.2) (3/2 * Ray.profile (3/2) f z.2)
    rw [abs_of_nonneg hv,abs_of_nonneg (by positivity : 0 ≤ 3/2 * Ray.profile (3/2) f z.2)] at hb
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (hZ z.1))
      (base_pos hh z.1 z.2).le).trans_eq ?_
    ring
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul (3/2)),integral_const_mul]
  linarith only [he]

end DeGregorio.Mixed

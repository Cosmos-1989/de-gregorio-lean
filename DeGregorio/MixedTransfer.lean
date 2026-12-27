module
public import DeGregorio.GradientTransfer
public import DeGregorio.DensityTransfer

/-!
# The two coefficients of the mixed interaction

At zero separation the exact error is proportional to 3c - 9/4.
It vanishes for the signed estimate. For separated centers with
nonnegative densities the pointwise majorant can be used before
the second pair of integrations by parts.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

set_option maxHeartbeats 800000 in
theorem coincidence (c x y : ℝ) :
    finalKernel c 0 x y - lifted (both c 0) x y = (3*c-9/4)*base 0 x y := by
  have hx := exp_pos x
  have hy := exp_pos y
  rw [lifted,mass_eq]
  unfold finalKernel base center share both cubeBoth nearBoth Kxy
  rw [W_sq hx hy 0,add_comm (exp y) (exp x)]
  unfold W
  simp only [add_zero,add_comm (exp y) (exp x)]
  field_simp
  ring

theorem majorize {h : ℝ} (hh : 0 ≤ h) (x y : ℝ) :
    lifted (both (99/100) h) x y < finalKernel (99/100) h x y := by
  rw [lifted_eq hh]
  have hv := kernel_majorant (exp_pos x) (exp_pos y) hh
  rw [G_mixed (exp_pos x) (exp_pos y) hh] at hv
  unfold finalKernel base center share
  rw [W_sq (exp_pos x) (exp_pos y) h,add_comm (exp y) (exp x)]
  exact hv

theorem signed_transfer {f g : ℝ → ℝ} (hf : Ray.Admissible (3/2) f)
    (hg : Ray.Admissible (3/2) g) :
    physical f g (mixed (3/4) 0) =
      pairing (Ray.gradient (3/2) f) (Ray.gradient (3/2) g) (comparison (3/4) 0) := by
  have he : finalKernel (3/4) 0 = lifted (both (3/4) 0) := by
    funext x y
    exact sub_eq_zero.mp (by rw [coincidence]; norm_num)
  rw [density_to_profile hf hg _ le_rfl,← profile_to_gradient hf.signal hg.signal _ le_rfl,he]

theorem pairing_mono {F G : ℝ → ℝ} {L R : ℝ → ℝ → ℝ}
    (hf : Integrable F) (hg : Integrable G) (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x)
    (l : Controlled L) (r : Controlled R) (h : ∀ x y, L x y ≤ R x y) :
    pairing F G L ≤ pairing F G R :=
  integral_mono (l.integral hf hg) (r.integral hf hg)
    (fun z => mul_le_mul_of_nonneg_left (h _ _) (mul_nonneg (hF z.1) (hG z.2)))

theorem profile_nonneg {f : ℝ → ℝ} (hf : ∀ r, 0 < r → 0 ≤ f r) (x : ℝ) :
    0 ≤ Ray.profile (3/2) f x := by
  rw [Ray.profile,intervalIntegral.integral_of_le (exp_pos x).le]
  exact div_nonneg (setIntegral_nonneg measurableSet_Ioc (fun r hr => hf r hr.1)) (by positivity)

theorem separated_transfer {f g : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hf : Ray.Admissible (3/2) f) (hg : Ray.Admissible (3/2) g)
    (hF : ∀ r, 0 < r → 0 ≤ f r) (hG : ∀ r, 0 < r → 0 ≤ g r) :
    physical f g (mixed (99/100) h) ≤
      pairing (Ray.gradient (3/2) f) (Ray.gradient (3/2) g) (comparison (99/100) h) := by
  rw [density_to_profile hf hg _ hh,← profile_to_gradient hf.signal hg.signal _ hh]
  exact pairing_mono hf.primitive.integrable hg.primitive.integrable (profile_nonneg hF)
    (profile_nonneg hG) (both_kernel _ hh).logBound (final_control _ hh)
    (fun x y => (majorize hh x y).le)

end DeGregorio.Mixed

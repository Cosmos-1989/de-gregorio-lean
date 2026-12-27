module
public import DeGregorio.LabelJets
public import DeGregorio.TimeStability
public import DeGregorio.Strip

/-!
# Period, orientation and image length

Uniqueness of two characteristics follows from a uniform spatial
Lipschitz bound on the time strip. It gives the winding number of the
lift without imposing a separate condition on the flow.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio

theorem spatial_bound {f : Field} (hf : Smooth f) (pf : Periodic f) (T : ℝ) :
    ∃ C, ∀ t ∈ Icc 0 T, ∀ x, |f t x| ≤ C := by
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (continuous_supNorm hf).continuousOn
  refine ⟨C, fun t ht x => (supNorm_bound (hf.space t).continuous (pf t) x).trans ?_⟩
  exact (le_abs_self _).trans (by simpa only [norm_eq_abs] using hc t ht)

theorem trajectory_unique {T : ℝ} (hT : 0 ≤ T) {u : Field} (hu : Smooth u) (pu : Periodic u)
    {x y : ℝ → ℝ} (he : x 0 = y 0)
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (u t (x t)) t)
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (u t (y t)) t) : x T = y T := by
  obtain ⟨C,hc⟩ := spatial_bound hu.space_smooth pu.space T
  have h := Energy.zero_initial (E := fun t => (x t - y t) ^ 2) (T := T) (C := 2 * C)
    (by simp [he]) (fun _ => sq_nonneg _) (fun t ht => by
      rw [uIcc_of_le hT] at ht
      have hd := ((hx t ht).fun_sub (hy t ht)).fun_pow 2
      refine ⟨_, hd, ?_⟩
      have hl := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := u t)
        (fun z _ => (hu.space_deriv t z).differentiableAt)
        (fun z _ => (Real.norm_eq_abs _).le.trans (hc t ht z))
        (mem_univ (y t)) (mem_univ (x t))
      simp only [Real.norm_eq_abs] at hl
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * |x t - y t| * (C * |x t - y t|) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
        _ = _ := by rw [show 2 * |x t - y t| * (C * |x t - y t|) =
                        2 * C * |x t - y t| ^ 2 by ring, sq_abs])
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

namespace RegularFlow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem lift (α : ℝ) : X T (α + 2 * π) = X T α + 2 * π := by
  apply trajectory_unique h.time h.final.hu h.final.pu
    (x := fun t => X t (α + 2 * π)) (y := fun t => X t α + 2 * π)
  · simp only [h.final.initial]
  · exact fun t ht => (h.holds t ht).ode_at _
  · intro t ht
    rw [h.final.pu t (X t α)]
    exact ((h.holds t ht).ode_at α).add_const _

theorem increasing : StrictMono (X T) :=
  strictMono_of_deriv_pos h.jac_pos

theorem length (a b : ℝ) :
    (∫ x in a..b, dx X T x) = X T b - X T a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h.final.smooth.space_deriv T x)
    ((h.final.smooth.space_smooth.space T).continuous.intervalIntegrable _ _)

theorem image_bound {a b : ℝ} (hl : b - a ≤ 2 * π) :
    (∫ x in a..b, dx X T x) ≤ 2 * π := by
  rw [h.length]
  have he := h.increasing.monotone (show b ≤ a + 2 * π by linarith)
  rw [h.lift] at he
  linarith

end RegularFlow
end DeGregorio

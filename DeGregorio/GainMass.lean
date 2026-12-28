module
public import DeGregorio.InsertFlux

/-! # The mass of the positive increments of either sign -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


def gain (f g : ℝ → ℝ) (x : ℝ) :=
  max 0 (max (max (g x) 0 - max (f x) 0) (max (-g x) 0 - max (-f x) 0))

variable {f g : ℝ → ℝ} {x y d c M H : ℝ}

theorem gain_nonneg (f g : ℝ → ℝ) (x : ℝ) : 0 ≤ gain f g x := le_max_left _ _

theorem gain_le (f g : ℝ → ℝ) (x : ℝ) : gain f g x ≤ |g x| :=
  max_le (abs_nonneg _) (max_le
    ((sub_le_self _ (le_max_right _ _)).trans (max_le (le_abs_self _) (abs_nonneg _)))
    ((sub_le_self _ (le_max_right _ _)).trans (max_le (neg_le_abs _) (abs_nonneg _))))

theorem gain_same (he : f x = g x) : gain f g x = 0 := by simp [gain,he]

theorem gain_cont (hf : Continuous f) (hg : Continuous g) : Continuous (gain f g) := by
  unfold gain
  fun_prop

theorem gain_periodic (hf : Function.Periodic f (2*π)) (hg : Function.Periodic g (2*π)) :
    Function.Periodic (gain f g) (2*π) := by
  intro a
  simp only [gain,hf a,hg a]

theorem gain_bound {G : ℝ → ℝ} (hc : Continuous G) (hp : Function.Periodic G (2*π))
    (hd : 0 < d) (hl : 32*d ≤ 2) (he : ∀ x, |x-c| ≤ π → 32*d < |x-c| → G x = 0)
    (hb : ∀ x, |x-c| ≤ π → G x ≤ H) :
    (∫ x in (0:ℝ)..2*π, G x) ≤ 66*d*H := by
  have hh : 33*d ≤ π := by linarith [pi_gt_three]
  have hi (a b : ℝ) := hc.intervalIntegrable (μ:=volume) a b
  have h₁ : (∫ x in c-π..c-33*d, G x) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_) (by simp)
    intro x hx
    rw [uIcc_of_le (by linarith : c-π ≤ c-33*d)] at hx
    exact he x (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
      (by linarith [neg_le_abs (x-c),hx.2])
  have h₂ : (∫ x in c+33*d..c+π, G x) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_) (by simp)
    intro x hx
    rw [uIcc_of_le (by linarith : c+33*d ≤ c+π)] at hx
    exact he x (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2])
      (by linarith [le_abs_self (x-c),hx.1])
  have ha := hp.intervalIntegral_add_eq 0 (c-π)
  rw [zero_add,show c-π+2*π = c+π by ring] at ha
  rw [ha,← intervalIntegral.integral_add_adjacent_intervals (hi (c-π) (c-33*d)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (c-33*d) (c+33*d)) (hi _ _),
    h₁,h₂,zero_add,add_zero]
  have hs := intervalIntegral.integral_mono_on (by linarith : c-33*d ≤ c+33*d)
    (hi _ _) (intervalIntegrable_const (c:=H)) (fun x hx =>
      hb x (by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hs
  exact hs.trans_eq (by ring)

theorem gain_mul (f g : ℝ → ℝ) (x y : ℝ) :
    max (g x) 0 * max (-g y) 0 ≤ max (f x) 0 * max (-f y) 0 +
      gain f g x * |g y| + gain f g y * |f x| := by
  have hp : max (g x) 0 - max (f x) 0 ≤ gain f g x :=
    (le_max_left ..).trans (le_max_right ..)
  have hn : max (-g y) 0 - max (-f y) 0 ≤ gain f g y :=
    (le_max_right ..).trans (le_max_right ..)
  have h₁ := mul_le_mul_of_nonneg_right hp (le_max_right (-g y) 0)
  have h₂ := mul_le_mul_of_nonneg_right hn (le_max_right (f x) 0)
  have h₃ := mul_le_mul_of_nonneg_left
    (max_le (neg_le_abs (g y)) (abs_nonneg _)) (gain_nonneg f g x)
  have h₄ := mul_le_mul_of_nonneg_left
    (max_le (le_abs_self (f x)) (abs_nonneg _)) (gain_nonneg f g y)
  linarith only [h₁,h₂,h₃,h₄]

end DeGregorio.Material

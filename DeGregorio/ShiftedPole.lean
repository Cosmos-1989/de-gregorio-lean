module
public import DeGregorio.WindowDisplacement
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Two truncated poles near a zero

For distance r between the centers, the common majorant decays
quadratically at infinity. The only logarithm comes from the
intermediate scales between r and one.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio.Line

def weight (r t : ℝ) := 1 / ((r+t)*(1+t))

theorem shift_near {r t U w : ℝ} (hr : 0 < r) (hu : 0 ≤ U)
    (hh : r ≤ 1/4) (ht : 0 ≤ t) (hn : t ≤ 2*r) (hw : |w| ≤ (t+r)*U)
    (a b : ℝ) :
    |w * (pole r a - pole r b)| ≤ 64*U*r*weight r t := by
  have h₁ := (abs_sub _ _).trans (add_le_add (pole_bound hr a) (pole_bound hr b))
  have h₂ : |w| * |pole r a - pole r b| ≤ 6*U := by
    have hb : |w| ≤ 3*r*U := hw.trans (mul_le_mul_of_nonneg_right (by linarith) hu)
    refine (mul_le_mul hb h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    ring
  rw [abs_mul]
  refine h₂.trans ?_
  rw [weight,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hd : (r+t)*(1+t) ≤ 3*r*2 :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hd (show 0 ≤ 6*U by positivity)).trans
    (by linarith only [mul_nonneg hu hr.le])

theorem shift_far {r t U w a b : ℝ} (hr : 0 < r) (hu : 0 ≤ U)
    (ht : 2*r < t) (ha : t ≤ |a|+r) (hb : t ≤ |b|+r) (hd : |a-b| = r)
    (hw : |w| ≤ |b| * U) (hm : |w| ≤ 2*π*U) :
    |w * (pole r a - pole r b)| ≤ 64*U*r*weight r t := by
  have hra : r < |a| := by linarith
  have hrb : r < |b| := by linarith
  have h₁ := hr.trans hra
  have h₂ := hr.trans hrb
  have ht' : 0 < t := by linarith
  have id : a⁻¹-b⁻¹ = (b-a)/(a*b) := by
    have := abs_pos.mp h₁
    have := abs_pos.mp h₂
    field_simp
  rw [pole,pole,ite_eq_left hra,ite_eq_left hrb,id,abs_mul,abs_div,abs_sub_comm b a,
    hd,abs_mul,← mul_div_assoc,weight,← mul_div_assoc,mul_one,div_le_div_iff₀
      (by positivity) (by positivity)]
  have h₃ : |w| * (1+t) ≤ 17*(|b| * U) := by
    have he : |w| * t ≤ 2*4*U*(2*|b|) := mul_le_mul
      (hm.trans (mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) hu))
      (by linarith) ht'.le (by positivity)
    linarith only [he,hw]
  calc
    _ = (|w| * (1+t))*(r+t)*r := by ring
    _ ≤ (17*(|b| * U))*(3*|a|)*r := mul_le_mul_of_nonneg_right
      (mul_le_mul h₃ (by linarith) (by positivity) (by positivity)) hr.le
    _ ≤ _ := by linarith only [show 0 ≤ |a| * |b| * U * r by positivity]

/-- A linear bound is needed only beyond the separation of the poles.
Inside it, the value of that bound at the separation suffices. -/
theorem shift_pole {r U x z y v : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (hu : 0 ≤ U)
    (hh : r ≤ 1/4) (hd : |x-z| = r) (hx : |x-y| ≤ r) (hz : |z-y| ≤ r)
    (hw : |f v| ≤ max r |v-z| * U) (hm : |f v| ≤ 2*π*U) :
    |f v * (pole r (x-v) - pole r (z-v))| ≤ 64*U*r*weight r |y-v| := by
  rw [abs_sub_comm v z] at hw
  rcases le_or_gt |y-v| (2*r) with hn|hn
  · refine shift_near hr hu hh (abs_nonneg _) hn (hw.trans ?_) _ _
    exact mul_le_mul_of_nonneg_right (max_le (le_add_of_nonneg_left (abs_nonneg _))
      (by linarith only [hz,abs_sub_le z y v])) hu
  rw [abs_sub_comm x y] at hx
  rw [abs_sub_comm z y] at hz
  rw [max_eq_right (show r ≤ |z-v| by linarith only [hz,abs_sub_le y z v,hn])] at hw
  exact shift_far hr hu hn (by linarith only [hx,abs_sub_le y x v])
    (by linarith only [hz,abs_sub_le y z v]) (by rw [sub_sub_sub_cancel_right,hd]) hw hm

end DeGregorio.Line

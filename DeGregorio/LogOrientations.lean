module
public import DeGregorio.LogCorrection

/-!
# Cancellation at zero displacement

The difference of orientations multiplies the common logarithm by
a smooth function vanishing at zero. The sum has only a logarithmic
singularity there.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def combo (m : ℕ) (P : ℝ → ℝ) (b h : ℝ) := oriented m P h + b * oriented m P (-h)

def smoothTerm (m : ℕ) (P : ℝ → ℝ) (b h : ℝ) :=
  exp (index m*h)*P (exp (-h)) + b*exp (index m*(-h))*(h+P (exp h))

def logWeight (m : ℕ) (b h : ℝ) := exp (index m*h) + b*exp (index m*(-h))

theorem separate (m : ℕ) (P : ℝ → ℝ) (b : ℝ) :
    combo m P b = fun h => smoothTerm m P b h + logWeight m b h * logGap h := by
  funext h
  have he (x : ℝ) : oriented m P x = exp (index m*x) * (logGap x + P (exp (-x))) := rfl
  rw [combo,he,he,neg_neg,logGap_reverse]
  unfold smoothTerm logWeight
  ring

theorem logWeight_smooth (m : ℕ) (b : ℝ) : Differentiable ℝ (logWeight m b) := by
  unfold logWeight
  fun_prop

namespace Correction
variable {m : ℕ} {P : ℝ → ℝ} (c : Correction m P)
include c

theorem smoothTerm_cont (b : ℝ) : Continuous (smoothTerm m P b) := by
  have hp := c.cont
  unfold smoothTerm
  fun_prop

theorem combo_meas (b : ℝ) : Measurable (combo m P b) := by
  rw [separate]
  exact (c.smoothTerm_cont b).measurable.add
    ((logWeight_smooth m b).continuous.measurable.mul logGap_meas)

theorem local_integrable (b : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (combo m P b) volume 0 a := by
  rw [separate]
  exact ((c.smoothTerm_cont b).intervalIntegrable _ _).add
    ((logGap_local ha).continuousOn_mul (logWeight_smooth m b).continuous.continuousOn)

theorem combo_small (b : ℝ) :
    Tendsto (fun h => combo m P b h * h) (𝓝[>] 0) (𝓝 0) := by
  have hs := (c.smoothTerm_cont b).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have ht := (logWeight_smooth m b).continuous.continuousWithinAt (s := Ioi 0) (x := 0)
    |>.tendsto
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (hs.mul hid).add (ht.mul logGap_small)
  rw [mul_zero,mul_zero,add_zero] at hh
  apply hh.congr'
  refine Eventually.of_forall (fun h => ?_)
  rw [separate]
  ring

theorem difference_zero : Tendsto (combo m P (-1)) (𝓝[>] 0) (𝓝 0) := by
  have hh := (logWeight_smooth m (-1) 0).hasDerivAt
  have hz := logGap_cancellation hh (by simp [logWeight])
  have he : smoothTerm m P (-1) 0 = 0 := by simp [smoothTerm]
  have ht := ((c.smoothTerm_cont (-1)).continuousWithinAt (s := Ioi 0) (x := 0)).tendsto.add hz
  rw [he,zero_add] at ht
  rw [separate]
  exact ht

end Correction
end DeGregorio.Ray

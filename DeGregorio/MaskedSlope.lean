module
public import DeGregorio.ArmCutoff
public import DeGregorio.HardyPole

/-! # The slope of an assigned ray is either the full absolute slope or zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Hardy


structure Masked (f v : ℝ → ℝ) (B b : ℝ) : Prop where
  smooth : SmoothDatum f
  profile : Flux.Profile f B
  zero : f 0 = 0
  stop : f b = 0
  size : b ∈ Ioc 0 (2*π)
  cont : Continuous v
  positive : ∀ r, 0 ≤ v r
  upper : ∀ r, v r ≤ |f r|
  outside : ∀ r, b ≤ r → v r = 0
  inner : (∀ r ∈ Ioo (0:ℝ) (start f B), v r = 0) ∨
    ∀ r ∈ Ioo (0:ℝ) (start f B), v r = |f r|

namespace Masked
variable {f v : ℝ → ℝ} {B b r : ℝ} (h : Masked f v B b)
include h

theorem start_bound : start f B ≤ b := start_le h.profile h.zero h.size.1 h.stop

theorem taylor_abs (hr : 0 ≤ r) :
    ‖|f r| - |deriv f 0| * r‖ ≤ B*r^2 := by
  rw [norm_eq_abs]
  simpa only [abs_mul,abs_of_nonneg hr] using
    (abs_abs_sub_abs_le_abs_sub (f r) (deriv f 0*r)).trans (Hardy.taylor h.profile h.zero r)

theorem asymptotics : Tip v (2*B) ∧ 0 ≤ slope v ∧ slope v ≤ |deriv f 0| := by
  let S := |deriv f 0|
  have hp := h.profile.pos
  have ht (r : ℝ) (hr : 0 < r) (hh : start f B ≤ r) : S*r ≤ B*r^2 := by
    rw [start] at hh
    have he := (div_le_iff₀ hp).mp hh
    exact (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by ring)
  have hu (r : ℝ) (hr : 0 < r) : v r ≤ B*r^2 + S*r := by
    have hg := h.taylor_abs hr.le
    rw [norm_eq_abs] at hg
    exact (h.upper _).trans (sub_le_iff_le_add.mp (abs_le.mp hg).2)
  rcases h.inner with hz|he
  · have hv : ∀ r, 0 < r → |v r-0*r| ≤ 2*B*r^2 := by
      intro r hr
      rw [zero_mul,sub_zero,abs_of_nonneg (h.positive r)]
      rcases lt_or_ge r (start f B) with hl|hl
      · rw [hz _ ⟨hr,hl⟩]; positivity
      linarith only [ht r hr hl,hu r hr]
    obtain ⟨ha,hb⟩ := tip_of_bound h.cont hv
    exact ⟨hb,ha.ge,ha.le.trans (abs_nonneg _)⟩
  have hv : ∀ r, 0 < r → |v r-S*r| ≤ 2*B*r^2 := by
    intro r hr
    rcases lt_or_ge r (start f B) with hl|hl
    · rw [he _ ⟨hr,hl⟩,← norm_eq_abs]
      exact (h.taylor_abs hr.le).trans (by linarith only [mul_nonneg hp.le (sq_nonneg r)])
    rw [abs_le]
    constructor <;> linarith only [ht r hr hl,hu r hr,h.positive r,mul_nonneg hp.le (sq_nonneg r)]
  obtain ⟨ha,hb⟩ := tip_of_bound h.cont hv
  exact ⟨hb,(abs_nonneg _).trans_eq ha.symm,ha.le⟩

end Masked
end DeGregorio.Local

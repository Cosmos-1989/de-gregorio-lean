module
public import DeGregorio.HardyEndpoint

/-! # Renormalizing a compact ray at its one-sided slope -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher


def slope (v : ℝ → ℝ) := limUnder (𝓝[>] (0:ℝ)) (fun r => v r/r)
def radialPart (v : ℝ → ℝ) (r : ℝ) := (v r-slope v*r)/r^2
def partTo (v : ℝ → ℝ) (b : ℝ) :=
  (∫ r in (0:ℝ)..b, radialPart v r) + slope v*log b
def moment (v : ℝ → ℝ) := partTo v (2*π)
def raw (v : ℝ → ℝ) (r : ℝ) := v r/r^2
def cutoff (v : ℝ → ℝ) (a : ℝ) :=
  (∫ r in a..2*π, raw v r) - slope v*log (1/a)

structure Tip (v : ℝ → ℝ) (C : ℝ) : Prop where
  cont : Continuous v
  rem : ∀ r, 0 < r → |v r-slope v*r| ≤ C*r^2

variable {v : ℝ → ℝ} {a b s C : ℝ}

theorem slope_from_bound (hh : ∀ r, 0 < r → |v r-s*r| ≤ C*r^2) :
    Tendsto (fun r => v r/r) (𝓝[>] (0:ℝ)) (𝓝 s) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h : Tendsto (fun r : ℝ => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_mul C
  refine squeeze_zero_norm' ?_ h
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hp := mem_Ioi.mp hr
  rw [Real.norm_eq_abs,show v r/r-s=(v r-s*r)/r by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (hh _ hp).trans_eq (by ring)

theorem tip_of_bound (hv : Continuous v) (hh : ∀ r, 0 < r → |v r-s*r| ≤ C*r^2) :
    slope v = s ∧ Tip v C := by
  have he : slope v = s := (slope_from_bound hh).limUnder_eq
  exact ⟨he,hv,by rw [he]; exact hh⟩

namespace Tip
variable (h : Tip v C)
include h

theorem limit : Tendsto (fun r => v r/r) (𝓝[>] (0:ℝ)) (𝓝 (slope v)) :=
  slope_from_bound h.rem

theorem bound (hr : 0 < a) : ‖radialPart v a‖ ≤ C := by
  rw [radialPart,norm_eq_abs,abs_div,abs_of_pos (pow_pos hr _),div_le_iff₀ (pow_pos hr _)]
  exact h.rem _ hr

theorem integrable (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (radialPart v) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_const (C:=C) measure_Ioc_lt_top.ne).mono' ?_ ?_
  · unfold radialPart
    have := h.cont
    exact (by fun_prop : Measurable (fun r => (v r - slope v*r)/r^2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact h.bound (ha.trans_lt hr.1)

theorem upper (hb : 0 ≤ b) : partTo v b ≤ C*b + slope v*log b := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f:=radialPart v)
    (C:=C) (a:=0) (b:=b) (by
      intro t ht
      rw [uIoc_of_le hb] at ht
      exact h.bound ht.1)
  rw [sub_zero,abs_of_nonneg hb,norm_eq_abs] at hh
  exact add_le_add ((le_abs_self _).trans hh) le_rfl

end Tip
end DeGregorio.Local

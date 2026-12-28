module
public import DeGregorio.CoarseDistortion

/-! # A lower scale that records the contracting strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow

def debit (u X : Field) (t z : ℝ) :=
  ∫ v in (0:ℝ)..t, min (dx u v (X v z)) 0

def contraction (u X : Field) (t z : ℝ) := exp (debit u X t z)

variable {w u X : Field} {T z R : ℝ}

theorem contraction_pos (u X : Field) (t z : ℝ) : 0 < contraction u X t z := exp_pos _

theorem contraction_le (ht : 0 ≤ T) : contraction u X T z ≤ 1 := by
  rw [contraction,exp_le_one_iff]
  rw [debit,← neg_nonneg,← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg ht (fun _ _ => neg_nonneg.mpr (min_le_right _ _))

theorem contraction_past (h : RegularFlow w u X T) (z : ℝ)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    dx X s z * contraction u X T z ≤ dx X T z := by
  let q : ℝ → ℝ := fun t => dx u t (X t z)
  have hc : Continuous q := h.final.hu.space_smooth.along h.final.smooth z
  let n := fun t => min (q t) 0
  have hn : Continuous n := hc.min continuous_const
  rw [(h.shrink hs).jac_exp,h.jac_exp,contraction,← exp_add,exp_le_exp]
  have h₁ : (∫ t in (0:ℝ)..s, n t) ≤ 0 := by
    rw [← neg_nonneg,← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs.1 (fun _ _ => neg_nonneg.mpr (min_le_right _ _))
  have h₂ := intervalIntegral.integral_mono_on hs.2
    (hn.intervalIntegrable (μ:=volume) s T) (hc.intervalIntegrable _ _)
    (fun _ _ => min_le_left _ _)
  change (∫ t in (0:ℝ)..s, q t) + (∫ t in (0:ℝ)..T, n t) ≤ ∫ t in (0:ℝ)..T, q t
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hn.intervalIntegrable 0 s) (hn.intervalIntegrable s T)]
  linarith only [h₁,h₂]

theorem contraction_lower (h : RegularFlow w u X T) (z : ℝ) :
    contraction u X T z ≤ dx X T z := by
  have hv := contraction_past h z (left_mem_Icc.mpr h.time)
  simpa only [h.initial_jets.1,one_mul] using hv

theorem sqrt_log {r : ℝ} (hr : 0 < r) (he : r ≤ 1) :
    r*(1+|log r|) ≤ 2*√r := by
  have hv := sqrt_pos.mpr hr
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv,log_sqrt hr.le] at hl
  have hh := mul_le_mul_of_nonneg_left hl hr.le
  rw [mul_sub,show r*(√r)⁻¹ = √r by
    rw [← div_eq_mul_inv,div_eq_iff hv.ne',← sq,sq_sqrt hr.le]] at hh
  rw [abs_of_nonpos (log_nonpos hr.le he)]
  linarith only [hr,hh]

theorem Modulus.half (m : Modulus u X T z R) (hp : 0 ≤ R)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : |x-X t z| ≤ 1/4) :
    |dx u t x-dx u t (X t z)| ≤ 512*R*√|x-X t z| := by
  rcases eq_or_lt_of_le (abs_nonneg (x-X t z)) with he|he
  · simp [sub_eq_zero.mp (abs_eq_zero.mp he.symm)]
  have hh := mul_le_mul_of_nonneg_left (sqrt_log he (by linarith)) hp
  linarith only [m t ht x he hx,hh]

end DeGregorio.Material

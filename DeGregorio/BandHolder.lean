module
public import DeGregorio.Available
public import DeGregorio.InsertShape
public import DeGregorio.Stretching

/-! # A uniform modulus for transported label corrections -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow Flux


structure Spread (w u X : Field) (T z R : ℝ) : Prop where
  expands : Expansion w u X T z
  level : 1024 ≤ R
  funds : ∀ t ∈ Icc 0 T, Available (w t) R

variable {w u X : Field} {T z r R x y : ℝ}

namespace Spread
variable (e : Spread w u X T z R)
include e

theorem flow : RegularFlow w u X T := e.expands.flow

theorem shrink {t : ℝ} (ht : t ∈ Icc 0 T) : Spread w u X t z R :=
  ⟨e.expands.shrink ht,e.level,fun _ hs => e.funds _ (Icc_subset_Icc_right ht.2 hs)⟩

theorem R_pos : 0 < R := by linarith only [e.level]

theorem strain {t : ℝ} (ht : t ∈ Icc 0 T) (a b : ℝ) :
    |dx u t a-dx u t b| ≤ 4*R*√|a-b| := by
  have h := e.flow.holds t ht
  have hq : SmoothDatum (dx u t) := ⟨h.hu.space_smooth.space _,h.pu.space _⟩
  exact half_power hq e.R_pos.le ((e.funds t ht).derivative_square hq h.strain.self_of_nhds) a b

theorem old_distance (b : Band X T z r) (hx : |x-z| ≤ r) (hy : |y-z| ≤ r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    |X t x-X t y| ≤ 4*|X T x-X T y| := by
  have h₁ := ((b.shrink ht.2 b.nonneg le_rfl).separation (e.flow.shrink ht) hx hy).2
  have h₂ : dx X t z ≤ dx X T z := e.expands.monotone ht (right_mem_Icc.mpr e.flow.time) ht.2
  linarith only [h₁,(b.separation e.flow hx hy).1,mul_le_mul_of_nonneg_right h₂ (abs_nonneg (x-y))]

theorem log_holder (b : Band X T z r) (hx : |x-z| ≤ r) (hy : |y-z| ≤ r) :
    |logJac X T x-logJac X T y| ≤ 8*R*√|X T x-X T y| := by
  have hc := e.flow.final.hu.space_smooth.along e.flow.final.smooth
  have hr := e.R_pos
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      |dx u t (X t x)-dx u t (X t y)| ≤ 8*R*√|X T x-X T y| := by
    have hh := sqrt_le_sqrt (e.old_distance b hx hy ht)
    rw [sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq two_pos.le]] at hh
    linarith only [e.strain ht (X t x) (X t y),
      mul_le_mul_of_nonneg_left hh hr.le]
  refine (e.flow.log_separation y x).trans ?_
  have hi := intervalIntegral.integral_mono_on e.flow.time
    (((hc x).sub (hc y)).abs.intervalIntegrable (μ:=volume) 0 T)
    intervalIntegrable_const he
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  exact hi.trans (mul_le_of_le_one_left (by positivity) (by linarith only [e.expands.brief]))

theorem jac_holder (b : Band X T z r) (hx : |x-z| ≤ r) (hy : |y-z| ≤ r) :
    |dx X T x-dx X T y| ≤ 16*(8*R*√|X T x-X T y|)*dx X T z := by
  let k := 8*R*√|X T x-X T y|
  have hr := e.R_pos
  have hk : 0 ≤ k := by unfold k; positivity
  have hj := e.flow.jac_pos z
  have hi := right_mem_Icc.mpr e.flow.time
  have hu := (b.bound _ hi y hy).2
  rcases le_or_gt k (1/4) with he|he
  · refine (e.flow.jac_close hk he (e.log_holder b hx hy)).trans ?_
    change 2*k*dx X T y ≤ 16*k*dx X T z
    linarith only [mul_le_mul_of_nonneg_left hu hk,mul_nonneg hk hj.le]
  change |dx X T x-dx X T y| ≤ 16*k*dx X T z
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right he.le hj.le,hu,
    (b.bound _ hi x hx).2,e.flow.jac_pos x,e.flow.jac_pos y,hj]

end Spread
end DeGregorio.Material

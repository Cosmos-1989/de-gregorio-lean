module
public import DeGregorio.PastScale
public import DeGregorio.MaterialBand
public import DeGregorio.FlowMaximum

/-! # Coarse distortion at the scale of the terminal strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher

def Modulus (u X : Field) (T z R : ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ x, 0 < |x-X t z| → |x-X t z| ≤ 1/4 →
    |dx u t x-dx u t (X t z)| ≤ 256*R*|x-X t z| * (1+|log (|x-X t z|)|)

variable {w u X : Field} {T z R r d : ℝ}

theorem modulus_of_level (h : RegularFlow w u X T)
    {c K₀ K₁ : ℝ} (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
    (hz : w 0 z = 0) :
    Modulus u X T z (running (current w X c K₀ K₁) T) :=
  fun t hs => ((h.strain_until hc hk ht t hs).2 (X t z)
    (((h.shrink hs).zero_iff z).mpr hz)).2.2

theorem Modulus.shrink (m : Modulus u X T z R) {s : ℝ} (hs : s ≤ T) :
    Modulus u X s z R :=
  fun t ht => m t (Icc_subset_Icc_right hs ht)

theorem Modulus.cut (m : Modulus u X T z R) (hp : 0 < R)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : |x-X t z| ≤ 1/4) :
    |dx u t x-dx u t (X t z)| ≤
      256*R*((1+2*log R)*|x-X t z| + 1/R^2) := by
  rcases eq_or_lt_of_le (abs_nonneg (x-X t z)) with he|he
  · rw [sub_eq_zero.mp (abs_eq_zero.mp he.symm)]
    simp only [sub_self,abs_zero,mul_zero,zero_add]
    positivity
  refine (m t ht x he hx).trans ?_
  rw [mul_assoc (256*R)]
  exact mul_le_mul_of_nonneg_left (log_cut he (by linarith) hp) (by positivity)

namespace Expansion
variable (e : Expansion w u X T z)
include e

theorem estimate {t : ℝ} (ht : t ∈ Icc 0 T) {y : ℝ}
    (hd : dx X T z * |y-z| ≤ d)
    (hx : |X t y-X t z| ≤ 2 * dx X t z * |y-z|) :
    |X t y-X t z| ≤ 4 * d * (1/U T (dx u T (X T z)) t^2) := by
  have hb := e.backward t ht
  have hu : 0 < U T (dx u T (X T z)) t :=
    denom_pos (zero_le_one.trans e.strain) ht.2
  refine hx.trans ?_
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [hd,mul_le_mul_of_nonneg_right hb (abs_nonneg (y-z))]

theorem coarse (m : Modulus u X T z R) (hp : 1024 ≤ R)
    (hr : 0 ≤ r) (hd : dx X T z * r ≤ d) (hs : d ≤ 1/16)
    (he : 65536 * R * (1+log R) * d ≤ dx u T (X T z)) :
    Band X T z r := by
  have hj := e.flow.jac_pos z
  have hd₀ := (mul_nonneg hj.le hr).trans hd
  have hT := e.flow.time
  have hq := zero_lt_one.trans_le e.strain
  have hp' : 0 < R := by linarith
  have hl := log_nonneg (by linarith : 1 ≤ R)
  refine (transfer e.flow hr ?_).1
  intro y hy hx
  have hc := e.flow.final.hu.space_smooth.along e.flow.final.smooth
  refine le_trans (intervalIntegral.integral_mono_on hT
    (((hc y).sub (hc z)).abs.intervalIntegrable _ _)
    ((bound_cont hq R d).intervalIntegrable_of_Icc hT) ?_)
    (bound_integral hT e.brief hq hp hd₀ he)
  intro t ht
  have hu := U_one hq.le ht.2
  have hh := e.estimate ht ((mul_le_mul_of_nonneg_left hy hj.le).trans hd) (hx t ht)
  have hb : |X t y-X t z| ≤ 1/4 := by
    have hle := div_le_self (zero_le_one : (0:ℝ) ≤ 1) (one_le_pow₀ hu (n := 2))
    have h₂ := mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*d by positivity)
    linarith only [hh,h₂,hs]
  refine (m.cut hp' ht hb).trans ?_
  calc
    _ ≤ 256*R*((1+2*log R)*(4*d*(1/U T (dx u T (X T z)) t^2))+1/R^2) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hh (by positivity)) _) (by positivity)
    _ = _ := by unfold bound; field_simp; ring

end Expansion
end DeGregorio.Material

module
public import DeGregorio.AdaptiveCost

/-! # An improved spatial test for the same witness -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow Boost StrainTime


namespace Seed

section
variable {f : ℝ → ℝ} {U z W C R : ℝ} {n : ℕ} {p : Plan f U} (d : Seed p z)

def fineWeight (W C : ℝ) (n : ℕ) := max (d.weight W n)
  (6144*testing*d.gain C^2/√(gamma (f:=f) (z:=z)))

theorem fine_weight (hr : d.threshold ≤ R) :
    d.weight W n * L R^3 ≤ d.fineWeight W C n * L R^7 := by
  have hp := zero_lt_one.trans_le d.outer_one
  have hs := d.scale hr
  have hw : 0 ≤ d.weight W n := (show 0 ≤ 48*d.outer by positivity).trans
    (d.weight_bounds W n).1
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hs.log_one (by decide))
    (pow_nonneg hs.log_pos.le _) (hw.trans (le_max_left _ _))

end
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)
variable {C : ℝ} {V : ℝ → ℝ} (hc : 1 ≤ C) (i : Improved u X T z R C V)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)

variable {W : ℝ} {n : ℕ} {v : Field} (a : Witness w X v z R T (d.price R)
    (Seed.gamma (f:=w 0) (z:=z)) d.bill (d.strip X R))

include h e hr hc i hv hn a

theorem fine_at (W : ℝ) (n : ℕ) (ht : t ∈ Icc 0 T) :
    Shell.Test (w t) (X t z) (d.fineWeight W C n*L R^7) (48*R)
      (3*d.strip X R t) (draw v t) (inverseScale (base R) (along X (dx u) z) V t) := by
  have hs := d.scale hr
  have hh := d.adaptive_strip h e hr hc i hv hn ht
  have hl := hs.price_floor (d.range hr).2.2 (e.expands.active t ht) (d.geometry h e hr ht).2
  obtain ⟨σ,ht',_⟩ := a.test t ht
  refine rescale_test ht' (d.comparison hr (d.fine_weight (W:=W) (n:=n) (C:=C) hr)).2.1 ?_
  have hv' := test_charge (by linarith only [e.level] : 1 ≤ R) hl
    (slope_pos (f:=w 0) (z:=z)) (G:=d.gain C) hh.2
  exact hv'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg hs.log_pos.le _)) (zero_le_one.trans hh.1))

end Seed
end DeGregorio.Material

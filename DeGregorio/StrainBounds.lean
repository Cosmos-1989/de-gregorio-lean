module
public import DeGregorio.StrainLedger

/-! # Pressure and strain estimates uniform in the terminal time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow StrainTime


structure Paid (w u X : Field) (z T C R : ℝ) : Prop where
  one : 1 ≤ C
  start : along X (dx u) z 0 + overhead (Fourier.mean (w 0))*T ≤ C
  price : StrainTime.price (Fourier.mean (w 0)) T (48*R) ≤ C
  first : (∫ t in (0:ℝ)..T, along X (dx u) z t) ≤ C*base R^54
  square : (∫ t in (0:ℝ)..T, along X (dx u) z t^2) ≤ C*base R^108
  moment : (∫ t in (0:ℝ)..T, √(along X (dx u) z t^7)) ≤ C*base R^189
  masses : (∫ t in (0:ℝ)..T, Shell.baseline w t) ≤ C*base R^54

variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)


theorem Seed.paid (hr : d.threshold ≤ R) (h : Stage w u X T U R) (e : Spread w u X T z R) :
    Paid w u X z T (d.budget R) R := by
  have hb := zero_le_one.trans (base_one (by linarith only [e.level] : 1 ≤ R))
  have hm := d.moments h e hr
  have hi := d.overhead_budget h e hr
  have hh := (d.budget_grows hr).2.2
  exact ⟨d.budget_one hr,hi.1,hi.2,hm.2.1.trans (mul_le_mul_of_nonneg_right hh (pow_nonneg hb _)),
    hm.2.2.trans (mul_le_mul_of_nonneg_right hh (pow_nonneg hb _)),hm.1.trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans hh)
        (pow_nonneg hb _)),d.baseline h e hr⟩

namespace Paid
variable {C C' : ℝ} (c : Paid w u X z T C R)
include c

theorem increase (hr : 1 ≤ R) (hc : C ≤ C') :
    Paid w u X z T C' R := by
  have hb := zero_le_one.trans (base_one hr)
  exact ⟨c.one.trans hc,c.start.trans hc,c.price.trans hc,
    c.first.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hb _)),
    c.square.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hb _)),
    c.moment.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hb _)),
    c.masses.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hb _))⟩

theorem pressure (hz : w 0 z = 0) (e : Spread w u X T z R) :
    let Q := along X (dx u) z
    let P := Shell.pressure u X z
    (∫ t in (0:ℝ)..T, 1+P t) ≤ 2*C*base R^108 ∧
    (∫ t in (0:ℝ)..T, (1+P t)/Q t) ≤ 2*C*base R^54 ∧
    (∫ t in (0:ℝ)..T, (1+P t)/Q t^2) ≤ 1+overhead (Fourier.mean (w 0))*T := by
  have hv := from_flow e.flow hz e.expands.active
  have hx := base_one (by linarith only [e.level] : 1 ≤ R)
  exact ⟨hv.pressure_le hx c.one c.start c.square,hv.first_le hx c.one c.start c.first,
    hv.second_integral⟩

end Paid
end DeGregorio.Material

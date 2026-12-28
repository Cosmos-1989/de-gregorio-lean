module
public import DeGregorio.Seed

/-! # Uniform geometry of the active test on the chosen strip -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


namespace Seed
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)

def label (X : Field) (R t : ℝ) := width X z (d.a/R) (1/L R^2) t
def strip (X : Field) (R t : ℝ) := dx X t z * d.label X R t / 8
def price (R : ℝ) := d.outer * L R^3

include hr
theorem price_one : d.outer ≤ d.price R :=
  le_mul_of_one_le_right (zero_le_one.trans d.outer_one) (one_le_pow₀ (d.scale hr).log_one)

theorem label_le : 0 < d.label X R t ∧ d.label X R t ≤ d.a/R := by
  have hv := div_pos d.pos (d.scale hr).level
  exact ⟨radius_pos hv _,radius_le hv.le _⟩

include h e
theorem geometry (ht : t ∈ Icc 0 T) :
    Fits X t z (1/L R^2) (d.label X R t) ∧
    trial d.C R (dx u t (X t z)) ≤ 8192*d.strip X R t := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h.start z d.zero) 2
  rw [sq_abs] at hs
  have hw := lower (e.expands.shrink ht) (d.scale hr) ((h.modulus z d.zero).shrink ht.2)
    (h.upper t ht z d.zero) ((mul_le_mul_of_nonneg_left hs two_pos.le).trans d.first)
  have hj := mul_pos ((h.flow.shrink ht).jac_pos z) (d.label_le hr (X:=X) (t:=t)).1
  change _ ∧ _ ≤ 64*dx X t z*d.label X R t at hw
  refine ⟨hw.1,?_⟩
  unfold strip
  linarith only [hw.2,hj]

theorem price_test (ht : t ∈ Icc 0 T) :
    2*Tube.factor (Tube.steps (d.strip X R t))*dx u t (X t z) ≤
      d.price R * R * d.strip X R t := by
  have hs := d.geometry h e hr ht
  have hp := (d.scale hr).level
  have hl := (d.scale hr).log_pos
  have hb := mul_pos ((h.flow.shrink ht).jac_pos z) (d.label_le hr (X:=X) (t:=t)).1
  apply ((d.scale hr).test_price (d.range hr).2.2 (e.expands.active t ht) hs.2).trans
  apply mul_le_mul_of_nonneg_right _ (by unfold strip; positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hp.le

theorem prepare (hz : deriv (w 0) z = 0) :
    ∃ V, Prepared w u X V T z U R (d.a/R) d.K p := by
  have hs := d.scale hr
  have hp := hs.level
  have h₀ : 1 ≤ R := by linarith only [hs.big]
  have hu := div_le_self d.pos.le h₀
  have hv := (div_le_div_of_nonneg_right d.narrow hp.le).trans (cap_range hs.big).1
  have hw := hv.trans (cap_range hs.big).2
  have hg : Gap (w 0) z (d.a/R) :=
    ⟨h.flow.first.w_data,d.zero,hz,div_pos d.pos hp,by linarith only [hw],
      fun x hx => d.isolated x (hx.trans (mul_le_mul_of_nonneg_left hu (by norm_num)))⟩
  have hi : Insertion w u X T z R (d.a/R) d.K :=
    ⟨e,hg,by linarith only [hw],hv,(cap_range hs.big).2,fine_small h₀ d.pos (d.range hr).2.1,
      d.one,d.shape,(d.geometry h e hr (right_mem_Icc.mpr h.flow.time)).1⟩
  obtain ⟨V,hV⟩ := hi.exists_series
  have hb := p.profile.pos
  exact ⟨V,hi,h,hV,(le_max_left _ _).trans (d.range hr).1,
    (mul_le_mul_of_nonneg_left hu (by positivity)).trans d.small⟩

end Seed
end DeGregorio.Material

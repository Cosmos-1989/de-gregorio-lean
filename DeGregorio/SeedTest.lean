module
public import DeGregorio.SeedWidth
public import DeGregorio.OrderedBudget

/-! # The same strip tests simple and multiple zeros -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


def draw (v : Field) (t : ℝ) := (Ray.dissipation (v t)).toReal

structure Witness (w X v : Field) (z R T K γ H : ℝ) (b : ℝ → ℝ) : Prop where
  test : ∀ t ∈ Icc 0 T, ∃ σ,
    Tube.AtZero (w t) (v t) (X t z) K R (b t) γ σ ∧ Tube.Inner (w t) (X t z) K (3*b t)
  integrable : IntervalIntegrable (draw v) volume 0 T
  total : (∫ s in (0:ℝ)..T, draw v s) ≤ H*size R
  retained : ∀ t ∈ Icc 0 T, ordered (v t) (cutoff R) ≤ H*size R

theorem draw_le (w : Field) (t : ℝ) : draw w t ≤ Material.energy w t := by
  unfold draw Material.energy
  linarith only [pow_nonneg (zero_le_one.trans (Fisher.mass_ge (w t))) 3]

namespace Seed
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)

include hr h e

theorem inserted (hz : deriv (w 0) z = 0) :
    ∃ v, Witness w X v z R T (d.price R) (gamma (f:=w 0) (z:=z)) d.bill (d.strip X R) := by
  obtain ⟨V,hv⟩ := d.prepare h e hr hz
  have hk := d.outer_one.trans (d.price_one hr)
  have h₀ : 1 ≤ R := by linarith only [e.level]
  have hp := (d.scale hr).level
  have ha : R*(d.a/R) ≤ 1 := by rw [mul_div_cancel₀ _ hp.ne']; exact d.narrow
  have ht := hv.integrated ha
  have hb := p.profile.pos
  refine ⟨activeProfile V X z R (d.a/R),?_,ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (size_one h₀))),
    fun _ hs => (hv.kept ha hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (zero_le_one.trans (size_one h₀)))⟩
  intro s hs
  have hi := hv.insert.now hv.series hs
  rw [gamma,ite_eq_left hz]
  have hu := mul_le_mul_of_nonneg_right (d.label_le hr (t:=s) (X:=X)).2 hp.le
  rw [div_mul_cancel₀ _ hp.ne'] at hu
  have hs' : 128*p.B*(d.label X R s)*R ≤ d.price R := by
    have hc := mul_le_mul_of_nonneg_left hu hb.le
    linarith only [hc,d.small,hk,mul_pos hb d.pos]
  refine ⟨1,hi.toNeedle.tube p.profile h₀ hk hs' (div_pos hi.toNeedle.pos (by norm_num)) ?_⟩
  unfold strip label
  exact le_of_eq (by ring)

theorem unchanged (hz : deriv (w 0) z ≠ 0) :
    Witness w X w z R T (d.price R) (gamma (f:=w 0) (z:=z)) d.bill (d.strip X R) := by
  have hk := d.outer_one.trans (d.price_one hr)
  have h₀ : 1 ≤ R := by linarith only [e.level]
  have hs := abs_pos.mpr hz
  have hp := (d.scale hr).level
  obtain ⟨σ,ho,hσ⟩ : ∃ σ, Moment.direction σ ∧ deriv (w 0) z = σ*|deriv (w 0) z| := by
    rcases le_total 0 (deriv (w 0) z) with hi|hi
    · exact ⟨1,Moment.right,by rw [abs_of_nonneg hi,one_mul]⟩
    exact ⟨-1,Moment.left,by rw [abs_of_nonpos hi]; ring⟩
  have hu := p.bounds h (d.range hr).1
  have hi : IntervalIntegrable (draw w) volume 0 T := by
    apply hu.2.1.mono_fun' (Ray.measurable_dissipation
      (ContDiff.continuous h.flow.final.hw)).ennreal_toReal.aestronglyMeasurable
    exact Eventually.of_forall fun t => by
      change ‖draw w t‖ ≤ Material.energy w t
      rw [norm_eq_abs,abs_of_nonneg (show 0 ≤ draw w t from ENNReal.toReal_nonneg)]
      exact draw_le w t
  refine ⟨?_,hi,(intervalIntegral.integral_mono_on h.flow.time hi hu.2.1
    (fun s _ => draw_le w s)).trans (hu.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (zero_le_one.trans (size_one h₀)))),fun t hs' =>
      (p.retained (h.shrink hs') ((le_max_left _ _).trans (d.range hr).1)).trans
        (mul_le_mul_of_nonneg_right (p.price_cap.trans (le_max_left _ _))
          (zero_le_one.trans (size_one h₀)))⟩
  intro s ht
  rw [gamma,ite_eq_right hz]
  have hb := d.geometry h e hr ht
  have hl := d.label_le hr (t:=s) (X:=X)
  have hj := mul_pos ((h.flow.shrink ht).jac_pos z) hl.1
  have hB := p.profile.pos
  have hK := (mul_le_mul_of_nonneg_left (p.slopes z d.zero)
    (by norm_num : (0:ℝ) ≤ 8)).trans (p.slope_price.trans
    ((le_max_left _ _).trans (d.price_one hr)))
  refine ⟨σ,simple_tube (h.flow.shrink ht) (hb.1.1.shrink le_rfl hl.1.le
    (by linarith only [hl.1])) p.profile d.zero hσ ho hs ?_ (div_pos hj (by norm_num)) ?_ ?_ hK hk hp⟩
  · exact (mul_le_mul_of_nonneg_left (hl.2.trans (div_le_self d.pos.le h₀))
      (by positivity)).trans (d.simple hz)
  · unfold strip
    linarith only [hb.1.2,(cap_range e.level).2,pi_gt_three]
  · unfold strip
    exact le_of_eq (by ring)

theorem witness :
    ∃ v, Witness w X v z R T (d.price R) (gamma (f:=w 0) (z:=z)) d.bill (d.strip X R) := by
  by_cases hz : deriv (w 0) z = 0
  · exact d.inserted h e hr hz
  exact ⟨w,d.unchanged h e hr hz⟩

end Seed
end DeGregorio.Material

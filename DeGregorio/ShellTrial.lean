module
public import DeGregorio.RayCosts

/-! # Testing the true solution inside and outside the transported interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


namespace Seed
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)
variable {v : Field} (a : Witness w X v z R T (d.price R)
    (Seed.gamma (f:=w 0) (z:=z)) d.bill (d.strip X R))
variable {W H : ℝ} {n : ℕ} (cover : Covered w X T z W n)
    (hc : d.weight W n * L R^3 ≤ H)

include hr hc
theorem comparison :
    1 ≤ H ∧ 48*d.price R ≤ H ∧ d.price R ≤ H := by
  have hl : 48*d.price R ≤ H := (d.lift_cover hr W n).1.trans hc
  have hp := d.outer_one.trans (d.price_one hr)
  exact ⟨by linarith,hl,by linarith⟩

include h e
theorem rough_price (ht : t ∈ Icc 0 T) :
    Tube.cost (d.strip X R t) (gamma (f:=w 0) (z:=z)) ≤
      H*(base R^135/along X (dx u) z t) := by
  have hr' : 1 ≤ R := by linarith only [e.level]
  have hg := slope_pos (f:=w 0) (z:=z)
  have hb := mul_pos ((h.flow.shrink ht).jac_pos z) (d.label_le hr (X:=X) (t:=t)).1
  have hd : 0 < d.strip X R t := div_pos hb (by norm_num)
  have hq := zero_lt_one.trans_le (e.expands.active t ht)
  have hl := (d.scale hr).log_pos
  have hs := (d.scale hr).level
  rw [Tube.cost,base_eq hr',along]
  have hp : d.price R ≤ H * √(gamma (f:=w 0) (z:=z)) := by
    have hh := mul_le_mul_of_nonneg_right (d.weight_bounds W n).2.1
      (show 0 ≤ L R^3 by positivity)
    rw [div_mul_eq_mul_div] at hh
    exact (div_le_iff₀ (by positivity)).mp (hh.trans hc)
  field_simp
  linarith only [d.price_test h e hr ht,mul_le_mul_of_nonneg_right hp
    (show 0 ≤ R*d.strip X R t by positivity)]

include a
theorem rough_at (ht : t ∈ Icc 0 T) :
    Shell.Test (w t) (X t z) H (48*R) (3*d.strip X R t) (draw v t)
      (base R^135/along X (dx u) z t) := by
  obtain ⟨σ,hv,_⟩ := a.test t ht
  exact rescale_test hv (d.comparison hr hc).2.1 (d.rough_price h e hr hc ht)

include cover
theorem trial :
    Shell.Trial w u X z T H (48*R) (fun t => 3*d.strip X R t) (draw v) := by
  have hp := (d.scale hr).level
  have hk := d.comparison hr hc
  refine ⟨h.flow,d.zero,e.expands.active,fun s hs => ?_,a.integrable,fun _ _ => ENNReal.toReal_nonneg⟩
  obtain ⟨σ,_,hi⟩ := a.test s hs
  refine ⟨hi.smooth,hk.1,by positivity,?_,?_,?_⟩
  · intro x
    have hv := (e.funds s hs).linear (((h.flow.shrink hs).zero_iff _).mpr d.zero) x
    linarith only [hv,mul_nonneg hp.le (abs_nonneg (x-X s z))]
  · exact fun x hx => (hi.local_bound x hx).trans (mul_le_mul_of_nonneg_left hk.2.2 (abs_nonneg _))
  intro ε he
  obtain ⟨α,β,hb⟩ := cover s hs 1 ⟨one_pos,by linarith only [pi_gt_three]⟩ ε ε he he
  refine ⟨n,W,α,β,hb,?_⟩
  change W+2*(n:ℝ)*Shell.factor (Fourier.mean (w s)) (48*R) ≤ H
  rw [(h.flow.shrink hs).mean]
  exact (d.lift_cover hr W n).2.trans hc

end Seed
end DeGregorio.Material

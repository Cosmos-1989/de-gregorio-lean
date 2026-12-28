module
public import DeGregorio.SeedTest

/-! # The active test and the actual running maximum -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher


variable {w u X v : Field} {U z R T t : ℝ} {p : Plan (w 0) U}

theorem active_level (h : RegularFlow w u X T) (hs : Short w T)
    {c K₀ K₁ : ℝ} (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
    (hu : ∀ z, w 0 z = 0 → |dx u 0 z| ≤ U)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ dx u t (X t z))
    (he : R = running (current w X c K₀ K₁) T) (hr : 1024 ≤ R)
    (hd : 4*chargeSum (w 0) c ≤ R) :
    Stage w u X T U R ∧ Spread w u X T z R := by
  subst R
  exact ⟨stage_level h hs hc hk ht hu,⟨h,hs,ha⟩,hr,available_of_level h hc hk ht le_rfl hd⟩

namespace Seed

theorem seventh (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)
    (a : Witness w X v z R T (d.price R) (gamma (f:=w 0) (z:=z)) d.bill (d.strip X R))
    (ht : t ∈ Icc 0 T) (hm : 4*mass (w t) ≤ dx u t (X t z))
    (hk : 4*d.price R ≤ dx u t (X t z)) :
    gamma (f:=w 0) (z:=z) * dx u t (X t z)^7 ≤
      256*d.price R^2*R^2*mass (w t)^3*draw v t := by
  obtain ⟨σ,hv,hi⟩ := a.test t ht
  have hf := h.flow.holds t ht
  exact hv.high hi (by linarith only [e.level]) (hf.hu.space_smooth.space t).continuous
    (hf.pu.space t) hf.strain.self_of_nhds hm hk (d.price_test h e hr ht)

end Seed
end DeGregorio.Material

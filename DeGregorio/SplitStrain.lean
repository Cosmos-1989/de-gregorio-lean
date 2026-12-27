module
public import DeGregorio.OppositeRay
public import DeGregorio.RootPole
public import DeGregorio.SourceSigns

/-! # The two contributions to the strain relative to its average -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Moment
open Line Mixed
variable {f : ℝ → ℝ} {P r y : ℝ}

theorem flip_test (hf : Flux.Test f P) : Flux.Test (flipped f) P :=
  hf.reversed.opposite

theorem flip_zero (hz : f 0 = 0) : flipped f 0 = 0 := by
  rw [flipped,neg_zero,hz,neg_zero]

def cross (g : ℝ → ℝ) (r : ℝ) := ∫ s in Ioi (0:ℝ), g s * K r s

theorem split_strain (hf : Flux.Test f P) (hz : f 0 = 0) (hr : 0 < r)
    (hi : Ray.IsPV (fun s => f s * Ray.rawOne r s) r y) :
    endpoint (transform f) r = -y + cross (flipped f) r := by
  apply bridge hf hr
  · have hn := hi.scale (-1)
    rw [neg_one_mul] at hn
    refine hn.congr ?_
    intro s hs he
    rw [raw_positive f hr hs he,neg_one_mul]
  have hj := cross_int (flip_test hf) (flip_zero hz) hr
  refine (Ray.IsPV.regular hj (-r)).congr ?_
  intro s hs _
  exact (raw_negative _ hr hs).symm

theorem ray_strain (hf : Flux.Test f P) (hz : f 0 = 0) :
    Ray.D (Ray.profile (3/2) f) ≠ ⊤ ∧
    IntegrableOn (fun r => f r * (endpoint (transform f) r - cross (flipped f) r)) (Ioi 0) ∧
    2 * (∫ r in Ioi (0:ℝ), f r * (endpoint (transform f) r - cross (flipped f) r)) =
      (Ray.D (Ray.profile (3/2) f)).toReal := by
  obtain ⟨hD,g,_,hg,hi,he⟩ := Ray.bounded_pv hf hz
  have hh : (fun r => f r * (endpoint (transform f) r - cross (flipped f) r))
      =ᵐ[volume.restrict (Ioi (0:ℝ))] fun r => -(f r * g r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [split_strain hf hz hr (hg r hr),add_sub_cancel_right,mul_neg]
  refine ⟨hD,(integrable_congr hh).mpr hi.integrable.neg,?_⟩
  rw [integral_congr_ae hh,integral_neg,mul_neg,he,neg_neg]

end DeGregorio.Moment

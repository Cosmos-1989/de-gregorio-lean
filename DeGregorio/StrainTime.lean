module
public import DeGregorio.PastStrain

/-! # Strain and pressure on a trajectory of zeros -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime
open Flow

structure Curve (Q P : ℝ → ℝ) (m T : ℝ) : Prop where
  time : 0 ≤ T
  active : ∀ t ∈ Icc 0 T, 1 ≤ Q t
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ P t
  cont : ContinuousOn P (Icc 0 T)
  law : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2 + m^2)/2-P t) t

theorem from_flow {w u X : Field} {T z : ℝ} (h : RegularFlow w u X T) (hz : w 0 z = 0)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ dx u t (X t z)) :
    Curve (along X (dx u) z) (fun t => Pressure.P (u t) (X t z)) (Fourier.mean (w 0)) T := by
  have zero (t) (ht : t ∈ Icc 0 T) : w t (X t z) = 0 := by
    rw [(h.shrink ht).advect,hz,zero_mul]
  refine ⟨h.time,ha,fun t ht => ((h.holds t ht).curvature _).1,?_,?_⟩
  · have hu := h.final.hu
    have hx := h.final.smooth
    have hc := hu.space_smooth.along hx z
    have hd := (hu.space_smooth.material hu).along hx z
    have he : Continuous (fun t => ((along X (dx u) z t)^2 + (Fourier.mean (w 0))^2)/2 -
        along X (material u (dx u)) z t) := by fun_prop
    refine he.continuousOn.congr ?_
    intro t ht
    dsimp only [along]
    rw [(h.holds t ht).strain_law,(h.shrink ht).mean,zero t ht]
    ring
  · intro t ht
    have he := (h.holds t ht).strain_deriv z
    rwa [(h.shrink ht).mean,show along X w z t = 0 from zero t ht,
      zero_pow (by decide : 2 ≠ 0),sub_zero] at he

namespace Curve
variable {Q P : ℝ → ℝ} {m T : ℝ} (h : Curve Q P m T)
include h

theorem positive (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < Q t :=
  zero_lt_one.trans_le (h.active t ht)

theorem continuous : ContinuousOn Q (Icc 0 T) :=
  continuous_of_derivatives h.law

theorem shrink {s : ℝ} (hs : s ∈ Icc 0 T) : Curve Q P m s :=
  ⟨hs.1,fun t ht => h.active t (Icc_subset_Icc_right hs.2 ht),
    fun t ht => h.nonneg t (Icc_subset_Icc_right hs.2 ht),
    h.cont.mono (Icc_subset_Icc_right hs.2),
    fun t ht => h.law t (Icc_subset_Icc_right hs.2 ht)⟩

theorem inv_law {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => (Q s)⁻¹) ((P t-m^2/2)/Q t^2-1/2) t := by
  have hp := h.positive t ht
  convert (h.law t ht).inv hp.ne' using 1
  field_simp
  ring

theorem inv_range {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 < (Q t)⁻¹ ∧ (Q t)⁻¹ ≤ 1 :=
  ⟨inv_pos.mpr (h.positive t ht),inv_le_one_of_one_le₀ (h.active t ht)⟩

end Curve
end DeGregorio.StrainTime

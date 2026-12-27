module
public import DeGregorio.ShellPhysical
public import DeGregorio.StrainGain
public import DeGregorio.RunningLevel

/-! # The same-sign interaction along a moving material zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

open Flow StrainTime

def source (w : Field) (z : ℝ → ℝ) (s : ℝ) :=
  ∫ p, interaction (w s) (z s) p ∂quadrant

def baseline (w : Field) (s : ℝ) := 1+(2*Fisher.mass (w s))^2

theorem source_meas {w : Field} {z : ℝ → ℝ} (hw : Smooth w) (hz : Continuous z) :
    Measurable (source w z) := by
  have hc : Continuous (Function.uncurry w) := hw.continuous
  have hm : Measurable (fun p : ℝ × (ℝ × ℝ) => interaction (w p.1) (z p.1) p.2) := by
    unfold interaction both arm
    exact (((hc.comp (continuous_fst.prodMk
      ((hz.comp continuous_fst).add (continuous_const.mul continuous_snd.fst)))).measurable.mul
      (hc.comp (continuous_fst.prodMk
      ((hz.comp continuous_fst).add (continuous_const.mul continuous_snd.snd)))).measurable).max
      measurable_const).div ((measurable_snd.fst.add measurable_snd.snd).pow_const _)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem source_nn (w : Field) (z : ℝ → ℝ) (s : ℝ) : 0 ≤ source w z s := by
  apply integral_nonneg_of_ae
  filter_upwards [quadrant_regular] with p hp
  exact div_nonneg (le_max_right _ _) (pow_nonneg (add_pos hp.1 hp.2.1).le _)

theorem baseline_cont {w : Field} (hw : Smooth w) : Continuous (baseline w) :=
  continuous_const.add ((continuous_const.mul (Fisher.mass_cont hw)).pow 2)

def pressure (u X : Field) (z s : ℝ) := Pressure.P (u s) (X s z)
def location (X : Field) (z s : ℝ) := X s z

structure Trial (w u X : Field) (z T K R : ℝ) (d D : ℝ → ℝ) : Prop where
  flow : RegularFlow w u X T
  zero : w 0 z = 0
  active : ∀ t ∈ Icc 0 T, 1 ≤ dx u t (X t z)
  data : ∀ t ∈ Icc 0 T, Data (w t) (X t z) K R (d t)
  energy : IntervalIntegrable D volume 0 T
  positive : ∀ t ∈ Icc 0 T, 0 ≤ D t

namespace Trial
variable {w u X : Field} {z T K R : ℝ} {d D N : ℝ → ℝ} (h : Trial w u X z T K R d D)
include h

theorem curve : Curve (along X (dx u) z) (pressure u X z) (Fourier.mean (w 0)) T :=
  from_flow h.flow h.zero h.active

theorem point (hn : ∀ t ∈ Icc 0 T, 0 < N t)
    (ht : ∀ t ∈ Icc 0 T, Test (w t) (X t z) K R (d t) (D t) (N t))
    (s : ℝ) (hs : s ∈ Icc 0 T) (b : ℝ) (hb : 0 < b) :
    source w (location X z) s ≤
      12*K^2*(baseline w s + (1+pressure u X z s)*N s/b + b^2*D s) := by
  have hf := h.flow.holds s hs
  exact ((h.data s hs).physical hf.u_data hf.hilbert (h.positive s hs) (hn s hs) (ht s hs) hb).2

theorem integrable (hc : ContinuousOn N (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 < N t)
    (ht : ∀ t ∈ Icc 0 T, Test (w t) (X t z) K R (d t) (D t) (N t)) :
    IntervalIntegrable (source w (location X z)) volume 0 T := by
  have hf := h.flow.final
  have hi : IntervalIntegrable (fun s => baseline w s + (1+pressure u X z s)*N s) volume 0 T :=
    ((baseline_cont hf.hw).continuousOn.add
      ((continuousOn_const.add h.curve.cont).mul hc)).intervalIntegrable_of_Icc h.flow.time
  have hj := ((hi.add h.energy).const_mul (12*K^2)).1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.flow.time]
  refine hj.integrable.mono' (source_meas hf.hw (hf.smooth.time z).continuous).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_eq_abs,abs_of_nonneg (source_nn _ _ _)]
  simpa only [div_one,one_pow,one_mul] using! h.point hn ht s (Ioc_subset_Icc_self hs) 1 one_pos

end Trial
end DeGregorio.Shell

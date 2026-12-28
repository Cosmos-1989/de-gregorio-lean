module
public import DeGregorio.Insertion
public import DeGregorio.SwitchCost

/-! # The retained energy after allowing for future updates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


def lost (w u X : Field) (t : ℝ) := mainTerm (w 0) (down u X t)
def reserve (B R l : ℝ) := 17160*R*(4096*B*l)
def adjusted (v w u X : Field) (B R l t : ℝ) :=
  Flux.energy (v t) + allowance (w 0) (fineCut R) + reserve B R l -
    ∫ s in (0:ℝ)..t, lost w u X s
def change (v w u X : Field) (t : ℝ) := rate (v t) (u t) - lost w u X t

variable {v w u X : Field} {B R T l z A K t : ℝ}

theorem lost_cont (h : RegularFlow w u X T) : Continuous (lost w u X) := by
  obtain ⟨_,p⟩ := profile_of_smooth h.profile_initial
  exact sum_cont p (down_cont h)

theorem change_cont (h : RegularFlow w u X T) (hv : Transport v u 0 T) :
    ContinuousOn (change v w u X) (Icc 0 T) := by
  have hi := hv.rate_continuous
  rw [uIcc_of_le h.time] at hi
  exact hi.sub (lost_cont h).continuousOn

theorem adjusted_cont (h : RegularFlow w u X T) (hv : Transport v u 0 T) (B R l : ℝ) :
    ContinuousOn (adjusted v w u X B R l) (Icc 0 T) := by
  have ha : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, rate (v s) (u s)) (Icc 0 T) := by
    simpa only [uIcc_of_le h.time] using
      intervalIntegral.continuousOn_primitive_interval' hv.rate_continuous.intervalIntegrable
        left_mem_uIcc
  have hb : ContinuousOn (fun t => ∫ s in (0:ℝ)..t, lost w u X s) (Icc 0 T) := by
    simpa only [uIcc_of_le h.time] using intervalIntegral.continuousOn_primitive_interval'
      ((lost_cont h).intervalIntegrable (μ:=volume) 0 T) left_mem_uIcc
  have hc : ContinuousOn (fun t => Flux.energy (v t)) (Icc 0 T) := by
    refine (ha.add (continuousOn_const (c:=Flux.energy (v 0)))).congr ?_
    intro t ht
    exact sub_eq_iff_eq_add.mp (hv.restrict left_mem_uIcc (by rwa [uIcc_of_le h.time])).energy_change
  exact ((hc.add continuousOn_const).add continuousOn_const).sub hb

theorem adjusted_deriv (h : RegularFlow w u X T) (hv : Transport v u 0 T)
    (ht : t ∈ Ioo 0 T) (B R l : ℝ) :
    HasDerivAt (adjusted v w u X B R l) (change v w u X t) t := by
  have hc := lost_cont h
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable (μ:=volume) 0 t) (hc.stronglyMeasurableAtFilter _ _) (hc.continuousAt)
  exact (((hv.energy_deriv ht).add_const _).add_const _).sub hi

theorem reserve_nonneg (hb : 0 ≤ B) (hr : 0 ≤ R) (hl : 0 ≤ l) :
    0 ≤ reserve B R l := by unfold reserve; positivity

theorem compensated_jump {f g : Field}
    (p : Profile (w 0) B) (m : Needle w u X t z (2*l) (f t))
    (n : Needle w u X t z l (g t)) (hm : 4 ≤ R)
    (hc : ∀ x, |w t x| ≤ R*|x-X t z|) :
    adjusted g w u X B R l t ≤ adjusted f w u X B R (2*l) t := by
  unfold adjusted reserve
  linarith only [n.jump p m hm hc]

end DeGregorio.Material

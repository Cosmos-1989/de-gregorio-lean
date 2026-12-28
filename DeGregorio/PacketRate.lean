module
public import DeGregorio.CarriedArm
public import DeGregorio.MaterialIntegral

/-! # The derivative of the pulled-back integrand before passage to the limit -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


def influx (v U φ J : ℝ → ℝ) (r : ℝ) := 2 * work v U (φ r) * J r

def rate (v U : ℝ → ℝ) := slope v*deriv U 0 + 2 * ∫ r in (0:ℝ)..2*π, work v U r

namespace Cycle

variable {w u X : Field} {ε a T t r : ℝ} {E : Set ℝ}
    (p : Cycle (w 0) E a) (h : RegularFlow w u X T) (he : Moment.direction ε)

variable (i : p.Index)
local notation "v" => p.arm w X ε i
local notation "φ" => path ε X (i:ℝ)
local notation "J" => stretch ε X (i:ℝ)
local notation "U" => speed ε u X (i:ℝ)
include h he

theorem packet_rate (hr : 0 < r) :
    HasDerivAt (fun s => change (v 0) (φ s) (J s) r)
      (influx (v T) (U T) (φ T) (J T) r) T := by
  have hw := (p.reparam h he i).width hr
  have hd := ((((stretch_time h he i r).fun_div
    (path_time h he i r) hw.ne').pow 2).const_mul (v 0 r)).sub_const (raw (v 0) r)
  apply hd.congr_deriv
  rw [influx,work,p.arm_transport h he]
  norm_num
  field_simp

theorem influx_space : ContinuousOn (influx (v T) (U T) (φ T) (J T)) (Ioc 0 (2*π)) := by
  have ha := p.reparam h he i
  obtain ⟨_,ht⟩ := ha.right
  have hu := speed_smooth h he i
  have hw (r : ℝ) (hr : r ∈ Ioc 0 (2*π)) := (ha.width hr.1).ne'
  have hc := ha.cont.continuousOn (s:=Ioc 0 (2*π))
  have hv := (ht.cont.comp ha.cont).continuousOn.div (hc.pow 2) (fun r hr => pow_ne_zero _ (hw r hr))
  have hd := (hu.derivative.1.continuous.comp ha.cont).continuousOn.sub
    ((hu.1.continuous.comp ha.cont).continuousOn.div hc hw)
  exact (continuousOn_const.mul (hv.mul hd)).mul ha.jac.continuousOn

theorem influx_time (hr : 0 < r) :
    ContinuousOn (fun s => influx (v s) (U s) (φ s) (J s) r) (Icc 0 T) := by
  have hd : Continuous (fun s => dx u s (X s (i+ε*r))) :=
    (show Continuous (Function.uncurry (dx u)) from h.final.hu.space_smooth.continuous).comp
      (continuous_id.prodMk (h.final.smooth.time _).continuous)
  have hj : Continuous (fun s => J s r) := (h.final.smooth.space_smooth.time _).continuous
  have hp : Continuous (fun s => φ s r) :=
    continuous_const.mul ((h.final.smooth.time _).continuous.sub (h.final.smooth.time _).continuous)
  have hu : Continuous (fun s => U s (φ s r)) := by
    have hc : Continuous (Function.uncurry u) := h.final.hu.continuous
    have hx := (h.final.smooth.time (i:ℝ)).continuous
    exact continuous_const.mul ((hc.comp (continuous_id.prodMk
      (hx.add (continuous_const.mul hp)))).sub (hc.comp (continuous_id.prodMk hx)))
  have hm (t : ℝ) (ht : t ∈ Icc 0 T) := ((p.reparam (h.shrink ht) he i).width hr).ne'
  have hv := (continuous_const (y:=v 0 r) |>.mul hj).continuousOn.div
    (hp.pow 2).continuousOn (fun t ht => pow_ne_zero _ (hm t ht))
  have hd' := hd.continuousOn.sub (hu.continuousOn.div hp.continuousOn hm)
  refine ((continuousOn_const (c:=(2:ℝ)) |>.mul (hv.mul hd')).mul hj.continuousOn).congr ?_
  intro s hs
  dsimp only [influx,work]
  rw [p.arm_transport (h.shrink hs) he,local_strain (h.shrink hs) he]
  rfl

end Cycle
end DeGregorio.Local

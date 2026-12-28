module
public import DeGregorio.ReserveBounds

/-! # The differential inequality for the compensated energy -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


def production (V : ℕ → Field) (X : Field) (z R A t : ℝ) :=
  (Ray.dissipation (activeProfile V X z R A t)).toReal

variable {w u X : Field} {V : ℕ → Field} {T z U R A K t : ℝ}
  {p : Plan (w 0) U}

theorem forcing_cont (h : RegularFlow w u X T) (p : Plan (w 0) U) (K R : ℝ) :
    ContinuousOn (forcing w u p K R) (Icc 0 T) :=
  continuousOn_const.add ((cost_cont h).div_const _)

namespace Prepared
variable (h : Prepared w u X V T z U R A K p)
include h

theorem rate_estimate (ht : t ∈ Icc 0 T) {n : ℕ} (hn : currentIndex X z R A t ≤ n) :
    change (V n) w u X t + (Ray.dissipation (V n t)).toReal/2 ≤
      damping K*adjusted (V n) w u X p.B R (radius A n) t + forcing w u p K R t := by
  have a := h.insert.at_index h.series ht hn
  have hB := p.profile.pos
  have hc := a.accurate (h.insert.spread.shrink ht) p.profile
    ((mul_le_mul_of_nonneg_left (radius_le h.insert.gap.pos.le _)
      (by positivity : 0 ≤ 4096*p.B)).trans h.small) (h.insert.fits ht hn).2
  have hw := a.flow.profile_final
  have hu : SmoothDatum (u t) := ⟨a.flow.final.hu.space t,a.flow.final.pu t⟩
  have hb := hc.rate_bound hw a.carry.final hu a.flow.final.strain.self_of_nhds
  change _ ≤ mainTerm (V n t) (dx u t) + _ at hb
  rw [a.gap.sum a.flow a.carry _ (a.flow.final.pu.space t),split a.flow p.profile] at hb
  have hi := (p.setup (h.stage.shrink ht) h.high).flux p.pay
  have hv := mul_le_mul_of_nonneg_left (h.retained ht n) (show 0 ≤ damping K by
    unfold damping; positivity)
  unfold forcing change lost damping
  unfold damping at hv
  linarith only [hi,hv,hb]

theorem estimate : IntervalIntegrable (production V X z R A) volume 0 T ∧
    (∫ t in (0:ℝ)..T, production V X z R A t) ≤ 2*exp (damping K) *
      (adjusted (V 0) w u X p.B R (radius A 0) 0 + ∫ t in (0:ℝ)..T, forcing w u p K R t) := by
  let F := fun n => adjusted (V n) w u X p.B R (radius A n)
  let D := fun n t => (Ray.dissipation (V n t)).toReal
  let P := fun n => change (V n) w u X
  have ht := h.stage.flow.time
  refine switch_cost (F:=F) (D:=D) (P:=P) ht (by linarith only [h.insert.spread.expands.brief])
    h.insert.mono h.insert.start (by unfold damping; positivity)
    (fun n => adjusted_cont h.stage.flow (h.series.transport n) _ _ _)
    (fun n t => h.jump n t) (h.nonneg (right_mem_Icc.mpr ht) _) (forcing_cont h.stage.flow p K R)
    (fun _ => h.forcing_nonneg) (fun n => change_cont h.stage.flow (h.series.transport n))
    (fun n => (Ray.measurable_dissipation
      (ContDiff.continuous (h.series.transport n).scalar)).ennreal_toReal)
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun n _ hs => adjusted_deriv h.stage.flow (h.series.transport n) hs _ _ _)
    (fun _ hs => h.rate_estimate hs le_rfl)

end Prepared
end DeGregorio.Material

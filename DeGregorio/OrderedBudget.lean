module
public import DeGregorio.InitialReserve

/-! # The retained ordered integral at every intermediate time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {w u X : Field} {V : ℕ → Field} {T z U R A K t : ℝ}
  {p : Plan (w 0) U}

theorem Plan.price_cap {f : ℝ → ℝ} (q : Plan f U) : q.price ≤ q.limit :=
  (le_mul_of_one_le_left q.price_pos.le
    (by linarith only [q.pay.large] : 1 ≤ 4*(q.G+1))).trans
    ((le_max_right _ _).trans (le_max_right _ _))

namespace Prepared
variable (h : Prepared w u X V T z U R A K p)
include h

theorem reserve_bound (ht : t ∈ Icc 0 T) :
    ordered (activeProfile V X z R A t) (fineCut R) ≤ exp (damping K) *
      (adjusted (V 0) w u X p.B R (radius A 0) 0 + ∫ t in (0:ℝ)..T, forcing w u p K R t) := by
  let F := fun n => adjusted (V n) w u X p.B R (radius A n)
  have hs := h.stage.flow.time
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hi := (forcing_cont h.stage.flow p K R).intervalIntegrable_of_Icc (μ:=volume) hs
  have ht' : t ≤ 1 := by linarith only [ht.2,h.insert.spread.expands.brief]
  have hu := intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (show ∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ forcing w u p K R s by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hy
      exact h.forcing_nonneg (Ioc_subset_Icc_self hy)) hi
  have hj : F (currentIndex X z R A t) t + (∫ _s in (0:ℝ)..t, (0:ℝ)) ≤ exp (damping K) *
      (F 0 0 + ∫ s in (0:ℝ)..t, forcing w u p K R s) := by
    refine joint_switches (P:=fun _ _ => 0) ht.1 ht' (h.insert.mono.mono sub) h.insert.start
      (by unfold damping; positivity)
      (fun n => (adjusted_cont h.stage.flow (h.series.transport n) _ _ _).mono sub)
      (fun n s hy => h.jump n s (sub hy)) (h.nonneg ht _)
      ((forcing_cont h.stage.flow p K R).mono sub |>.intervalIntegrable_of_Icc ht.1)
      (fun _ hy => h.forcing_nonneg (sub hy)) (fun _ => intervalIntegrable_const)
      (fun _ _ => le_rfl) ?_
    intro s hy
    have hy' := sub (Ioo_subset_Icc_self hy)
    refine ⟨_,adjusted_deriv h.stage.flow (h.series.transport _)
      ⟨hy.1,hy.2.trans_le ht.2⟩ _ _ _,?_⟩
    rw [add_zero]
    exact (le_add_of_nonneg_right (div_nonneg ENNReal.toReal_nonneg two_pos.le)).trans
      (h.rate_estimate hy' le_rfl)
  rw [intervalIntegral.integral_zero,add_zero] at hj
  exact ((h.retained ht _).trans hj).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (exp_pos _).le)

theorem kept (ha : R*A ≤ 1) (ht : t ∈ Icc 0 T) :
    ordered (activeProfile V X z R A t) (cutoff R) ≤ p.expense K*size R := by
  obtain ⟨_,pf⟩ := profile_of_smooth (h.insert.now h.series ht).carry.final
  have hl := h.insert.spread.level
  have hh := fine_le hl
  have hv : ordered (activeProfile V X z R A t) (cutoff R) ≤
      ordered (activeProfile V X z R A t) (fineCut R) := by
    rw [(pf.ordered_split (fine_ok hl).pos hh).2]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hh
      (fun _ _ => div_nonneg (mass_nonneg ..) (by positivity)))
  have hp := ordered_pos pf (cutoff_fine hl).pos
  have hu := h.reserve_bound ht
  have hd := (hv.trans hu).trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.opening_bound ha) h.forcing_bound) (exp_pos _).le)
  rw [Plan.expense]
  linarith only [hd,hp]

end Prepared
end DeGregorio.Material

module
public import DeGregorio.QuietPairs

/-! # Integrating the one-sign estimate on arbitrary regular prefixes -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "R" => scaleAt w X c K₀ K₁

include b

theorem short_time (ht : t ∈ Ico 0 T) : t ≤ 1 := by
  linarith only [ht.2,b.short.1.trans (Flat.horizon_bounds _).2.1]

theorem integral_of_rate {D : ℝ → ℝ} {F A B : ℝ} (ht : t ∈ Ico 0 T)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : IntervalIntegrable D volume 0 t)
    (he : (∫ s in (0:ℝ)..t, D s) = F)
    (hg : ∀ s ∈ Icc 0 t, D s ≤ A * (R s * L (R s)) + B*cost (R t)) :
    F ≤ (A+B)*charge R t := by
  obtain ⟨hc,hn,_⟩ := cumulative b ht
  have hi := (hc.intervalIntegrable_of_Icc (μ:=volume) ht.1).const_mul A
  have hh := intervalIntegral.integral_mono_on ht.1 hd (hi.add intervalIntegrable_const) hg
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,he,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    sub_zero,smul_eq_mul] at hh
  have hp := zero_le_one.trans (cost_one (large b ht))
  refine hh.trans ?_
  rw [add_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp) ha)
  exact (mul_le_of_le_one_left (mul_nonneg hb hp) (short_time b ht)).trans
    (mul_le_mul_of_nonneg_left (base_le b ht) hb)

theorem quiet_controls {W : ℝ} (hw : 1 ≤ W) (hq : Quiet w X c T W) :
    ControlsAtTop R T (info w X c) := by
  obtain ⟨m⟩ := plan b.datum (startCost u)
  have ha := fee_nn b hw
  have hp : 0 ≤ m.limit := by linarith only [m.large]
  have hb : 0 ≤ 8/π*m.limit := by positivity
  suffices hh : ControlsAtTop R T (fun t => info w X c t - info w X c 0) by
    exact (hh.add (constant b (info w X c 0))).mono (fun _ _ => le_of_eq (sub_add_cancel ..).symm)
  refine ⟨m.limit,_,m.large,add_nonneg ha hb,fun t ht hr => ?_⟩
  obtain ⟨hc,he⟩ := prefix_rate b ht
  refine integral_of_rate b ht ha hb (hc.intervalIntegrable_of_Icc ht.1) he (fun s hs => ?_)
  refine (quiet_rate b hw hq ⟨hs.1,hs.2.trans_lt ht.2⟩).trans (add_le_add le_rfl ?_)
  rw [mul_assoc (8/π)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mass_square b m ht hr s hs).trans (mul_le_mul_of_nonneg_left
    (size_le_cost (large b ht)) hp)

theorem quiet_bound {W : ℝ} (hw : 1 ≤ W) (hq : Quiet w X c T W) :
    ∃ M, ∀ t ∈ Ico 0 T, norm3 (w t) ≤ M := b.bounded (of_information b (quiet_controls b hw hq))

theorem transitions (h : Critical w u X T) :
    (retained (w 0) (exceptional w X T)).Nonempty := by
  by_contra he
  obtain ⟨W,hw,hq⟩ := quiet_of_empty b (Set.not_nonempty_iff_eq_empty.mp he)
  exact no_information b h (quiet_controls b hw hq)

end DeGregorio.Closure

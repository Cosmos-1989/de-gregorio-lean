module
public import DeGregorio.SignalSegment
public import DeGregorio.SignalScales

/-! # An integral bound uniform up to the open terminal time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


theorem use_plan {w u X : Field} {T R U : ℝ} {f : ℝ → ℝ} (m : Plan f U)
    (he : w 0 = f) (h : Stage w u X T U R) (hr : m.limit ≤ R) :
    ∀ t ∈ Icc 0 T, mass (w t)^2 ≤ m.limit*size R := by
  subst f
  exact (m.bounds h hr).1

variable {w u X : Field} {T c K₀ K₁ W t : ℝ} {Z A : Finset ℝ}
    (b : Restart w u X T c K₀ K₁)
variable (p : Segment w u X t) (ht : t ∈ Ico 0 T)
    (g : Windows (w 0) (exceptional w X T) c Z A)
    (hw : 1 ≤ W) (ho : ∀ v ∈ omitted (w 0) (exceptional w X T), ∀ s ∈ Ico 0 T,
      |w s (X s v)| ≤ W)

include b g hw ho

theorem signal_estimate {P : ℝ → ℝ} (hp : Sufficient P)
    (ha : ActiveEstimate w X T (scaleAt w X c K₀ K₁) P) :
    Estimate (scaleAt w X c K₀ K₁) T (signal w u X c K₀ K₁ Z) P := by
  obtain ⟨H,B,hl,hb,he⟩ := ha.total g.active
  obtain ⟨m⟩ := plan b.datum (startCost u)
  have hm : 0 ≤ m.limit := by linarith only [m.large]
  have hj := k_one (b.level_at (left_mem_Ico.mpr b.before.pos))
  refine ⟨max H m.limit,allowance (w 0) c Z K₁ W m.limit B,hl.trans (le_max_left ..),
    allowance_nn b.datum hj hw hm hb _ _,fun s hs hr => ?_⟩
  obtain ⟨p⟩ := b.before.segment s hs
  have hh := prefix_signal b p hs g
  have hv := (signal_eq p c K₀ K₁ Z).mono (uIcc_of_le hs.1).subset
  refine ⟨hh.1.intervalIntegrable_of_Icc hs.1,?_⟩
  obtain ⟨hi,ht⟩ := he s hs ((le_max_left _ _).trans hr)
  have hq := activity_eq p A
  rw [intervalIntegral.integral_congr hq] at ht
  have hf := hi.congr_uIoo (hq.mono uIoo_subset_uIcc_self)
  have hx := use_plan m p.w₀ (b.stage hs p) ((le_max_right _ _).trans hr)
  have hu := hp _ (show 1 ≤ scaleAt w X c K₀ K₁ s by
    linarith only [hl,(le_max_left _ _).trans hr])
  have h₀ := constants b p
  have hT : s ≤ 1 := by linarith only [hs.2,b.short.1.trans (Flat.horizon_bounds _).2.1]
  have hn v (h : v ∈ Icc 0 s) : current p.W p.Y c K₀ K₁ v ≤ scaleAt w X c K₀ K₁ s := by
    rw [p.levels_eq c K₀ K₁ h]
    exact running_dominates (b.compact_interval hs).1 h
  have hk := total_payment p.regular (centers_zero b p g) h₀.1 b.big h₀.2 hT hw hm hn hu.1
    (prefix_selection b p hs g hw ho) (fun j h => exceptional_zero b p j (g.active j h))
    (fun v h => (hx v h).trans (mul_le_mul_of_nonneg_left hu.2 hm)) hf ht
  rw [p.w₀] at hk
  rw [intervalIntegral.integral_congr hv]
  exact hk

end DeGregorio.Crossing

module
public import DeGregorio.FisherSaving

/-! # The flux bound when large pairs of the dangerous order are absent -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


def Quiet (w X : Field) (c T W : ℝ) : Prop :=
  ∀ s ∈ Ico 0 T, ∀ x ∈ Ioo (X s c) (X s c+2*π),
    ∀ y ∈ Ioc x (x+π), w s x < -W → w s y ≤ W

def rootFee (f : ℝ → ℝ) (c K W : ℝ) := 96 * slopes f c + 8/π*(64*K*W)

def velocity (w u X : Field) (c s : ℝ) := Fisher.rate (w s) (dx u s) (X s c)

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "R" => scaleAt w X c K₀ K₁

variable {W : ℝ}

include b

theorem quiet_of_empty (he : retained (w 0) (exceptional w X T) = ∅) :
    ∃ W, 1 ≤ W ∧ Quiet w X c T W := by
  obtain ⟨W,_,ho⟩ := b.before.covered b.short
  have h : Windows (w 0) (exceptional w X T) c ∅ ∅ := by
    constructor <;> simp [he]
  refine ⟨max 1 W,le_max_left ..,fun s hs x hx y hy hn => le_of_not_gt fun hp => ?_⟩
  obtain ⟨p⟩ := b.before.segment s hs
  have h₀ : Windows (p.W 0) (exceptional w X T) c ∅ ∅ := by rwa [p.w₀]
  have h₁ := h₀.captures p.regular (b.before.sparse b.short) (le_max_left 1 W)
    (by
      intro v hv
      rw [p.w₀] at hv
      rw [p.w_end,p.x_end]
      exact (ho v hv s hs).trans (le_max_right _ _)) (constants b p).1
  rw [p.w_end,p.x_end] at h₁
  obtain ⟨i,hi,_⟩ := h₁ x hx y hy hn hp
  exact Finset.notMem_empty _ hi

theorem prefix_rate (ht : t ∈ Ico 0 T) :
    ContinuousOn (velocity w u X c) (Icc 0 t) ∧
    (∫ s in (0:ℝ)..t, velocity w u X c s) = info w X c t - info w X c 0 := by
  obtain ⟨p⟩ := b.before.segment t ht
  have he : EqOn (velocity w u X c) (velocity p.W p.U p.Y c) (Icc 0 t) := by
    intro s hs
    rw [velocity,velocity,dx,dx,p.hw s hs,p.hu s hs,p.hx s hs]
  have hc := p.regular.rate_cont c
  refine ⟨hc.congr he,?_⟩
  rw [intervalIntegral.integral_congr (he.mono (uIcc_of_le ht.1).subset),
    info,info,← p.w_end,← p.w₀,← p.x_end,← p.hx 0 (left_mem_Icc.mpr ht.1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (p.regular.total_cont (constants b p).1)
    (fun _ hs => p.regular.fisher_deriv (constants b p).1 hs)
    (hc.intervalIntegrable_of_Icc ht.1)

theorem fee_nn (hw : 1 ≤ W) : 0 ≤ rootFee (w 0) c K₁ W := by
  have hk := zero_lt_one.trans_le (k_one (b.level_at (left_mem_Ico.mpr b.before.pos)))
  have hh := zero_lt_one.trans_le hw
  have hv := slopes_nn (w 0) c
  unfold rootFee
  positivity

theorem rate_le (ht : t ∈ Ico 0 T) :
    velocity w u X c t ≤ 96*slopes (w 0) c*R t + 8/π*interaction (w t) := by
  obtain ⟨p⟩ := b.before.segment t ht
  have he := constants b p
  have hu := (p.levels_eq c K₀ K₁ (right_mem_Icc.mpr ht.1)).le.trans (b.current_le ht).2
  have hh := flux_control p.regular he.1 b.big he.2 hu
  rw [velocity,dx,← p.w_end,← p.x_end,← p.u_end,← p.w₀]
  rw [← show dx p.U t = deriv (p.U t) from rfl,p.regular.final_pair]
  linarith only [hh]

theorem quiet_rate (hw : 1 ≤ W) (hq : Quiet w X c T W) (ht : t ∈ Ico 0 T) :
    velocity w u X c t ≤
      rootFee (w 0) c K₁ W * (R t*L (R t)) + 8/π*mass (w t)^2 := by
  have hc : Captures (w t) (X t) ∅ (X t c) W :=
    fun x hx y hy hn hp => ((hq t ht x hx y hy hn).not_gt hp).elim
  have hi := capture (b.level_at ht) (b.current_le ht).2 hw hc (by simp)
  rw [Finset.sum_empty,add_zero,overhead] at hi
  have hd := le_mul_of_one_le_right (zero_le_one.trans (large b ht)) (one_log (large b ht))
  have hf := mul_le_mul_of_nonneg_left hd (slopes_nn (w 0) c)
  unfold rootFee
  linarith only [rate_le b ht,mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8/π),hf]

end DeGregorio.Closure

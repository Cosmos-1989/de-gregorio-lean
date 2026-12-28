module
public import DeGregorio.RestartLevel
public import DeGregorio.Continuation

/-! # The running maximum on each regular prefix -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Material Fisher


def accumulated (R : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, R s*L (R s)

def Saved (R : ℝ → ℝ) (T : ℝ) : Prop :=
  ∃ A C p : ℝ, 0 ≤ C ∧ 0 ≤ p ∧ ∀ t ∈ Ico 0 T, A ≤ R t →
    R t ≤ C*(1+R t^(1999/2000:ℝ)*L (R t)^p+accumulated R t)

theorem Saved.bounded {R : ℝ → ℝ} {T : ℝ} (h : Saved R T)
    (hc : ∀ t ∈ Ico 0 T, ContinuousOn R (Icc 0 t)) (hr : ∀ t ∈ Ico 0 T, 1 ≤ R t) :
    ∃ M, ∀ t ∈ Ico 0 T, R t ≤ M := by
  obtain ⟨A,C,p,hC,hp,hh⟩ := h
  obtain ⟨K,hK,hb⟩ := Continuation.absorption (by norm_num : (0:ℝ)<1/2000) hp hC
  rw [show (1:ℝ)-1/2000 = 1999/2000 by norm_num] at hb
  let B := max A K
  have hB : 1 ≤ B := hK.trans (le_max_right ..)
  refine ⟨exp ((1+log B)*exp (B*T)-1),fun t ht => ?_⟩
  have hi : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1,hs.2.trans_lt ht.2⟩
  apply le_trans (b:=exp ((1+log B)*exp (B*t)-1))
  · apply Continuation.osgood ht.1 hB R (hc t ht) (fun _ hs => hr _ (hi hs))
    intro s hs
    have hn : 0 ≤ accumulated R s := by
      apply intervalIntegral.integral_nonneg hs.1
      intro v hv
      have hu := hr v (hi (Icc_subset_Icc_right hs.2 hv))
      exact mul_nonneg (zero_le_one.trans hu) (add_nonneg zero_le_one (log_nonneg hu))
    rcases le_total A (R s) with he|he
    · exact (hb _ _ hn (hh s (hi hs) he)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    exact he.trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (zero_le_one.trans hB) (le_add_of_nonneg_right hn)))
  exact exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (zero_le_one.trans hB)))
    (add_nonneg zero_le_one (log_nonneg hB))) le_rfl)

namespace Restart
variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
include b

theorem compact_interval (ht : t ∈ Ico 0 T) :
    ContinuousOn (current w X c K₀ K₁) (Icc 0 t) ∧
    ContinuousOn (scaleAt w X c K₀ K₁) (Icc 0 t) ∧
    MonotoneOn (scaleAt w X c K₀ K₁) (Icc 0 t) := by
  obtain ⟨p⟩ := b.before.segment t ht
  have hz : p.W 0 c = 0 := by rw [p.w₀]; exact b.root
  have hc := (p.regular.current_cont hz b.big K₁).congr (p.levels_eq c K₀ K₁).symm
  exact ⟨hc,running_cont ht.1 hc,running_mono hc⟩

theorem level_at (ht : t ∈ Ico 0 T) :
    LevelBounds (w t) (X t c) (supNorm (deriv (w 0))) K₀ K₁ := by
  obtain ⟨p⟩ := b.before.segment t ht
  rw [← p.w_end,← p.x_end,← p.w₀]
  exact p.regular.uniform_levels (by rw [p.w₀]; exact b.root) b.big
    (by rw [p.w₀]; exact b.coefficient) t (right_mem_Icc.mpr ht.1)

theorem current_le (ht : t ∈ Ico 0 T) :
    1 ≤ current w X c K₀ K₁ t ∧ current w X c K₀ K₁ t ≤ scaleAt w X c K₀ K₁ t :=
  ⟨(b.level_at ht).one,running_dominates (b.compact_interval ht).1 (right_mem_Icc.mpr ht.1)⟩

theorem norm_at (ht : t ∈ Ico 0 T) :
    norm3 (w t) ≤ exp (scaleAt w X c K₀ K₁ t) := by
  have hl := (b.level_at ht).mass_log
  have hm := mass_ge (w t)
  have hp := (exp_pos _).trans_le b.big
  have hn := norm3_nonneg (w t)
  have hh : log (K₀+norm3 (w t)) ≤ current w X c K₀ K₁ t :=
    (le_add_of_nonneg_left (zero_le_one.trans hm)).trans hl
  exact (le_add_of_nonneg_left hp.le).trans
    ((log_le_iff_le_exp (by positivity)).mp (hh.trans (b.current_le ht).2))

end Restart
end DeGregorio

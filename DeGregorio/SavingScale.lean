module
public import DeGregorio.BootstrapGain
public import DeGregorio.TerminalSaving
public import DeGregorio.HeightGain

/-! # The scale of the error in the continuation inequality -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


def cost (R : ℝ) := R^(1999/2000:ℝ)*L R^100

theorem one_log {R : ℝ} (hr : 1 ≤ R) : 1 ≤ L R :=
  le_add_of_nonneg_right (log_nonneg hr)

theorem cost_one {R : ℝ} (hr : 1 ≤ R) : 1 ≤ cost R :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow hr (by norm_num)) (one_le_pow₀ (one_log hr))

theorem size_le_cost {R : ℝ} (hr : 1 ≤ R) : size R ≤ cost R :=
  mul_le_mul (rpow_le_rpow_of_exponent_le hr (by norm_num : (2/5:ℝ) ≤ 1999/2000))
    (pow_le_pow_right₀ (one_log hr) (by decide : 3 ≤ 100))
    (pow_nonneg (zero_le_one.trans (one_log hr)) _)
    (zero_le_one.trans (one_le_rpow hr (by norm_num)))

theorem logSize_le_cost {R : ℝ} (hr : 1 ≤ R) : logSize R ≤ cost R :=
  mul_le_mul (rpow_le_rpow_of_exponent_le hr (by norm_num : (17/30:ℝ) ≤ 1999/2000))
    (pow_le_pow_right₀ (one_log hr) (by decide : 4 ≤ 100)) (by positivity)
    (zero_le_one.trans (one_le_rpow hr (by norm_num)))

def charge (R : ℝ → ℝ) (t : ℝ) := cost (R t)+accumulated R t

def ControlsAtTop (R : ℝ → ℝ) (T : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ D C : ℝ, 1024 ≤ D ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T, D ≤ R t → F t ≤ C*charge R t

def info (w X : Field) (c t : ℝ) := information (w t) (X t c)

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)

local notation "R" => scaleAt w X c K₀ K₁

include b

theorem large (ht : t ∈ Ico 0 T) : 1 ≤ R t :=
  (b.current_le ht).1.trans (b.current_le ht).2

theorem cumulative (ht : t ∈ Ico 0 T) :
    ContinuousOn (fun s => R s*L (R s)) (Icc 0 t) ∧
    0 ≤ accumulated R t ∧ ∀ s ∈ Icc 0 t, accumulated R s ≤ accumulated R t := by
  have hp (s) (hs : s ∈ Icc 0 t) := large b ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hn (s) (hs : s ∈ Icc 0 t) : 0 ≤ R s*L (R s) :=
    mul_nonneg (zero_le_one.trans (hp s hs)) (zero_le_one.trans (one_log (hp s hs)))
  have h := (b.compact_interval ht).2.1
  have hc : ContinuousOn (fun s => R s * L (R s)) (Icc 0 t) := h.mul (continuousOn_const (c:=(1:ℝ)) |>.add
    (h.log (fun s hs => (zero_lt_one.trans_le (hp s hs)).ne')))
  refine ⟨hc,intervalIntegral.integral_nonneg ht.1 hn,fun s hs => ?_⟩
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) ht.1
  have ha := (hc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ:=volume) hs.1
  unfold accumulated
  rw [← intervalIntegral.integral_add_adjacent_intervals ha (ha.symm.trans hi)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hs.2
    (fun v hv => hn v ⟨hs.1.trans hv.1,hv.2⟩))

theorem base_le (ht : t ∈ Ico 0 T) : cost (R t) ≤ charge R t :=
  le_add_of_nonneg_right (cumulative b ht).2.1

theorem charged (ht : t ∈ Ico 0 T) : 1 ≤ charge R t :=
  (cost_one (large b ht)).trans (base_le b ht)

end DeGregorio.Closure

module
public import DeGregorio.RemainderWeights

/-! # Integrating the mixed comparison remainder on a regular prefix -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


def combined (w X : Field) (A : Finset ℝ) (s : ℝ) :=
  activity w X A s + mass (w s)^2

def Across (ρ : ℝ → ℝ) (T : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ D C : ℝ, 1024 ≤ D ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T, D ≤ ρ t →
    IntervalIntegrable (g (ρ t)) volume 0 t ∧
      (∫ s in (0:ℝ)..t, g (ρ t) s) ≤ C*cost (ρ t)

theorem integral_error {ρ F G : ℝ → ℝ} {T : ℝ}
    (hf : Estimate ρ T F fineSize) (hg : Estimate ρ T G finalSize) :
    Across ρ T (fun r s => error r (F s) (G s)) := by
  obtain ⟨A,B,ha,hb,h⟩ := hf
  obtain ⟨C,D,hc,hd,g⟩ := hg
  refine ⟨max A C,B+D,ha.trans (le_max_left ..),add_nonneg hb hd,fun t ht hr => ?_⟩
  obtain ⟨h₁,h₂⟩ := h t ht ((le_max_left ..).trans hr)
  obtain ⟨h₃,h₄⟩ := g t ht ((le_max_right ..).trans hr)
  have hu : 1 ≤ ρ t := by linarith only [(le_max_left ..).trans hr,ha]
  have hi := h₁.const_mul (coarse (ρ t))
  have hj := h₃.const_mul (thin (ρ t))
  refine ⟨hi.add hj,?_⟩
  unfold error
  rw [intervalIntegral.integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,add_mul]
  have he := mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (coarse_one hu))
  have hv := mul_le_mul_of_nonneg_left h₄ (thin_nonneg hu)
  rw [mul_left_comm] at he hv
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_left (coarse_fine hu) hb))
    (hv.trans (mul_le_mul_of_nonneg_left (thin_final hu) hd))

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "R" => scaleAt w X c K₀ K₁

variable {A Z : Finset ℝ}
include b

theorem squared : Estimate R T (fun s => mass (w s)^2) fineSize := by
  obtain ⟨m⟩ := plan b.datum (startCost u)
  have hm : 0 ≤ m.limit := by linarith only [m.large]
  refine ⟨m.limit,m.limit,m.large,hm,fun t ht hr => ?_⟩
  obtain ⟨p⟩ := b.before.segment t ht
  have hc : ContinuousOn (fun s => mass (w s)^2) (Icc 0 t) := by
    apply ((mass_cont p.regular.final.hw).pow 2).continuousOn.congr
    intro s hs
    exact congrArg (fun f => mass f^2) (p.hw s hs).symm
  have hi := hc.intervalIntegrable_of_Icc (μ:=volume) ht.1
  have h := intervalIntegral.integral_mono_on ht.1 hi intervalIntegrable_const
    (mass_square b m ht hr)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  exact ⟨hi,h.trans ((mul_le_of_le_one_left (mul_nonneg hm
    (zero_le_one.trans (size_one (large b ht)))) (short_time b ht)).trans
      (mul_le_mul_of_nonneg_left (mass_fine _ (large b ht)) hm))⟩

theorem payment (ha : ∀ i ∈ A, i ∈ exceptional w X T)
    (hz : ∀ i ∈ Z, i ∈ centers (w 0) (exceptional w X T)) :
    ∃ V, Controls w X T c K₀ K₁ Z V ∧
      Across R T (fun r s => error r (combined w X A s) (V s)) := by
  obtain ⟨V,hv,he⟩ := final_signal b hz
  exact ⟨V,hv,integral_error ((sublinear_sum b ha).add (squared b)) he⟩

end DeGregorio.Closure

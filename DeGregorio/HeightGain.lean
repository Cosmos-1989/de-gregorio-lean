module
public import DeGregorio.HeightEnvelope

/-! # Sublinear growth of the logarithmic norm on every prefix -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher Sobolev


def logSize (R : ℝ) := smallHeight R * L R^4

theorem logSize_one {R : ℝ} (hr : 1 ≤ R) : 1 ≤ logSize R :=
  one_le_mul_of_one_le_of_one_le (one_le_rpow hr (by norm_num))
    (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg hr)))

namespace Plan

variable {w u X : Field} {K₀ K₁ U R T z : ℝ} {f : ℝ → ℝ}

def gain (p : Plan f U) := 2232*growth (supNorm (deriv f))*(1+p.limit)
def logCost (p : Plan f U) (K₀ : ℝ) := log (K₀+1)+height f+p.gain

theorem gain_one (p : Plan f U) (hf : SmoothDatum f) : 1 ≤ p.gain := by
  have hp := p.large
  have hs := sup_nonneg hf.derivative
  have hg : 2 ≤ growth (supNorm (deriv f)) := le_add_of_nonneg_right (by positivity)
  unfold gain
  nlinarith only [hp,hg]

theorem logCost_ge (p : Plan f U) (hk : exp 1 ≤ K₀) : p.gain ≤ p.logCost K₀ := by
  unfold logCost
  have hh := log_nonneg (le_add_of_nonneg_left ((exp_pos _).le.trans hk) : 1 ≤ K₀+1)
  exact le_add_of_nonneg_left (add_nonneg hh (height_ge f))

variable (p : Plan (w 0) U) (h : Stage w u X T U R) (hr : p.limit ≤ R)
include h hr

theorem factor :
    heightRate R (supNorm (deriv (w 0))) *
    (T+(∫ t in (0:ℝ)..T, mass (w t)^3)/R^(2/5:ℝ)) ≤ p.gain*logSize R := by
  have hp : 1 ≤ R := by linarith only [hr,p.large]
  have ht : T ≤ 1 := by linarith only [h.short.1,(Flat.horizon_bounds (Fourier.mean (w 0))).2.1]
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hp)
  have hv := (p.bounds h hr).2
  have hm := intervalIntegral.integral_mono_on h.flow.time
    (show IntervalIntegrable (fun t => mass (w t)^3) volume 0 T from
      ((mass_cont h.flow.final.hw).pow 3).intervalIntegrable _ _) hv.1 (fun t _ =>
        le_add_of_nonneg_left (add_nonneg zero_le_one ENNReal.toReal_nonneg))
  have hs := sup_nonneg h.flow.profile_initial.derivative
  have hg : 0 ≤ heightRate R (supNorm (deriv (w 0))) := by
    unfold heightRate smallHeight growth
    have := zero_lt_one.trans_le hl
    have := zero_lt_one.trans_le hp
    positivity
  have h₀ := zero_lt_one.trans_le hp
  have hx : (∫ t in (0:ℝ)..T, mass (w t)^3)/R^(2/5:ℝ) ≤ p.limit*L R^3 := by
    rw [div_le_iff₀ (by positivity)]
    exact (hm.trans hv.2).trans_eq (by unfold size; ring)
  have hi := add_le_add (ht.trans (one_le_pow₀ hl (n:=3))) hx
  apply (mul_le_mul_of_nonneg_left hi hg).trans_eq
  unfold heightRate gain logSize
  ring

theorem logarithm (hz : w 0 z = 0) (hk : exp 1 ≤ K₀)
    (hc : coefficient (w 0) z (supNorm (deriv (w 0))) ≤ K₁)
    (he : running (current w X z K₀ K₁) T ≤ R) :
    log (K₀+norm3 (w T)) ≤ p.logCost K₀*logSize R ∧
    (∫ t in (0:ℝ)..T, envelope w u t) ≤ p.gain*logSize R := by
  have hl := h.flow.uniform_levels hz hk hc
  have hv := h.flow.current_cont hz hk K₁
  have hp : 1 ≤ R := by linarith only [hr,p.large]
  let c := fun s => X s z
  have hi (t : ℝ) (ht : t ∈ Icc 0 T) : level (w t) (c t) K₀ K₁ ≤ R :=
    (running_dominates hv ht).trans he
  have hh := growth_height h.flow hp c hl hi
  refine ⟨?_,(integrated_envelope h.flow hp c hl hi).trans (p.factor h hr)⟩
  have h₀ := log_nonneg (le_add_of_nonneg_left ((exp_pos _).le.trans hk) : 1 ≤ K₀+1)
  unfold logCost
  linarith only [log_le_height (f:=w T) hk,hh,p.factor h hr,
    le_mul_of_one_le_right (add_nonneg h₀ (height_ge (w 0))) (logSize_one hp)]

end Plan
end DeGregorio.Material

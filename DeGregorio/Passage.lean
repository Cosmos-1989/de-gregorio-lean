module
public import DeGregorio.Riccati
public import DeGregorio.EndpointPropagation

/-! # A low strain value controls all subsequent stretching on a short interval -/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
open Flow Flat

def Short (w : Field) (T : ℝ) : Prop :=
  T ≤ horizon (Fourier.mean (w 0)) ∧ 100 * K w * T ≤ 1

theorem Short.shrink {w : Field} {T t : ℝ} (h : Short w T) (ht : t ≤ T) : Short w t :=
  ⟨ht.trans h.1, (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (by norm_num) (zero_le_one.trans (threshold_bound _)))).trans h.2⟩

namespace RegularFlow

variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem upper (x : ℝ) : RiccatiUpper (along X (dx u) x) (Fourier.mean (w 0)) 0 T := by
  intro t ht
  have hs := h.shrink ht
  have hd := hs.final.strain_deriv x
  rw [hs.mean] at hd
  exact ⟨_, hd, by linarith only [(hs.final.curvature (X t x)).1, sq_nonneg (along X w x t)]⟩

theorem barrier {s x : ℝ} (ht : Short w T) (hs : s ∈ Icc 0 T)
    (hq : dx u s (X s x) ≤ 3 * K w) : dx u T (X T x) < 4 * K w := by
  have hc := h.final.hu.space_smooth.along h.final.smooth x
  have hk : 1 ≤ K w := threshold_bound _
  have hm : Fourier.mean (w 0) ^ 2 ≤ K w ^ 2 := by
    suffices |Fourier.mean (w 0)| ≤ K w by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
    unfold K threshold
    linarith [abs_nonneg (Fourier.mean (w 0))]
  have hp : 0 < K w := zero_lt_one.trans_le hk
  have h₁ := mul_le_mul_of_nonneg_right ht.2 hp.le
  have h₂ := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hs.2)
  have h₃ := mul_nonneg (sq_nonneg (K w)) hs.1
  have hl : ((4*K w)^2 + Fourier.mean (w 0)^2) / 2 * (T-s) < 4*K w - 3*K w := by
    linarith only [h₁,h₂,h₃,hp]
  have he := ((h.upper x).restrict hs.1 le_rfl).compare hs.2 hc hq (by positivity) hl.le
  exact he.trans_lt (by linarith only [hl])

theorem sub_transport {s : ℝ} (hs : s ∈ Icc 0 T) (x : ℝ) :
    w T (X T x) = w s (X s x) * exp (∫ t in s..T, dx u t (X t x)) := by
  have hc : Continuous (fun t => dx u t (X t x)) :=
    h.final.hu.space_smooth.along h.final.smooth x
  rw [h.advect, (h.shrink hs).advect, h.jac_exp, (h.shrink hs).jac_exp, mul_assoc, ← exp_add,
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s T)]

theorem amplification {s x : ℝ} (ht : Short w T) (hs : s ∈ Icc 0 T)
    (hq : dx u s (X s x) ≤ 3 * K w) :
    |w T (X T x)| ≤ |w s (X s x)| * exp 1 := by
  have hc : Continuous (fun t => dx u t (X t x)) :=
    h.final.hu.space_smooth.along h.final.smooth x
  have hl := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hs.2
    (hc.intervalIntegrable s T) (g := fun _ => 4 * K w)
    intervalIntegrable_const (fun t h' =>
      ((h.shrink ⟨hs.1.trans h'.1, h'.2⟩).barrier (ht.shrink h'.2) ⟨hs.1,h'.1⟩ hq).le)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hl
  rw [h.sub_transport hs, abs_mul, abs_of_pos (exp_pos _)]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hl.trans ?_)) (abs_nonneg _)
  have hk : 0 ≤ K w := zero_le_one.trans (threshold_bound _)
  linarith only [ht.2, mul_nonneg hk hs.1]

end RegularFlow
end DeGregorio

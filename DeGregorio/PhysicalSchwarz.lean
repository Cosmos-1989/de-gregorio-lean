module
public import DeGregorio.ReverseSystem
public import DeGregorio.Oscillator

/-!
# The Schwarzian estimate from the periodic equation

Normalize the time interval by its physical length and the conserved
mean. The bound on the vorticity controls the product of the oscillator
frequency and the duration in particle time, even if that duration is
arbitrarily large.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio
open Flow
namespace Flat

def horizon (m : ℝ) := 1 / (100 * (1 + m ^ 2))
def threshold (m : ℝ) := 10 * (1 + |m|)

theorem horizon_bounds (m : ℝ) :
    0 < horizon m ∧ horizon m ≤ 1 / 100 ∧ |m| / 2 * horizon m ≤ 1 := by
  unfold horizon
  refine ⟨by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg m])
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|m| - 1), sq_abs m, sq_nonneg m]

theorem threshold_bound (m : ℝ) : 1 ≤ threshold m := by
  unfold threshold
  linarith [abs_nonneg m]

end Flat

namespace RegularFlow
open Flat
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem freq_bound (α : ℝ) (hw : ∀ t ∈ Icc 0 T, |w t (X t α)| ≤ 1) :
    |w 0 α * ∫ t in (0 : ℝ)..T, jac X α t| ≤ T := by
  have cj : Continuous (jac X α) := (h.final.smooth.space_smooth.time α).continuous
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs h.time).trans ?_
  have hle := intervalIntegral.integral_mono_on (μ := volume) h.time
    ((continuous_const.mul cj).abs.intervalIntegrable 0 T)
    (g := fun _ => (1 : ℝ)) intervalIntegrable_const
    (f := fun t => |w 0 α * jac X α t|) (fun t ht => by
      change |w 0 α * dx X t α| ≤ 1
      rw [← (h.shrink ht).advect]
      exact hw t ht)
  simpa using hle

set_option maxHeartbeats 600000 in
theorem schwarz_bound (ht : T ≤ horizon (Fourier.mean (w 0))) (α : ℝ)
    (hδ : forcing w α ≤ 1 / 100)
    (hq : ∀ t ∈ Icc 0 T, 1 ≤ dx u t (X t α))
    (hw : ∀ t ∈ Icc 0 T, |w t (X t α)| ≤ 1) :
    schwarz X T α ≤ 6 * dx (dx (dx u)) 0 α ^ 2 + 100 / 239 * grad X T α ^ 2 := by
  rcases h.time.eq_or_lt with h₀|hT
  · rw [← h₀, h.initial_schwarz]
    positivity
  let J := jac X α
  have cj : Continuous J := (h.final.smooth.space_smooth.time α).continuous
  let Z := ∫ t in (0 : ℝ)..T, J t
  obtain ⟨hz, s, c⟩ := reverse_clock hT cj (fun t ht => (h.shrink ht).jac_pos α)
  have cs : ContinuousOn s (Icc 0 Z) :=
    fun r hr => (c.rate r hr).continuousAt.continuousWithinAt
  have hf : |w 0 α * Z| ≤ 1 / 100 :=
    (h.freq_bound α hw).trans (ht.trans (horizon_bounds _).2.1)
  let a := along X (dx (dx u)) α ∘ s
  let b := along X (dx w) α ∘ s
  let L := fun r => Pressure.Λ (u (s r)) (w (s r)) (X (s r) α)
  let A := fun r => -grad X (s r) α
  let q := along X (dx u) α ∘ s
  let P := fun r => Pressure.P (u (s r)) (X (s r) α)
  let Px := fun r => deriv (Pressure.P (u (s r))) (X (s r) α)
  let k := |Fourier.mean (w 0)| / 2
  have hk : 0 ≤ k := by unfold k; positivity
  have ca : ContinuousOn a (Icc 0 Z) :=
    (h.final.hu.space_smooth.space_smooth.along h.final.smooth α).comp_continuousOn cs
  have cb : ContinuousOn b (Icc 0 Z) :=
    (h.final.hw.space_smooth.along h.final.smooth α).comp_continuousOn cs
  have cl : ContinuousOn L (Icc 0 Z) :=
    (curvature_continuous h.time h.holds α).comp cs c.maps
  have hcur (r : ℝ) (hr : r ∈ Icc 0 Z) := (h.holds (s r) (c.maps hr)).curvature (X (s r) α)
  have hl : ∀ r ∈ Icc 0 Z, 1 / 3 ≤ L r := by
    intro r hr
    exact le_trans (by nlinarith only [hq (s r) (c.maps hr)]) (hcur r hr).2.1
  have hU := particle_curvature hz hf hk A a b L P Px (J ∘ s) q (fun r => T - s r)
    (fun _ hr => h.reverse_A c hr) (by simp [A, c.stop, h.initial_grad])
    (fun _ hr => h.reverse_a c hr) cb cl (fun _ hr => (hcur _ hr).1)
    (fun r hr => le_trans (by norm_num) (hl r hr)) (fun _ hr => (hcur _ hr).2.2)
    (fun r hr => ⟨sub_nonneg.mpr (c.maps hr).2,
      (mul_le_mul_of_nonneg_left ((sub_le_self T (c.maps hr).1).trans ht) hk).trans
        (horizon_bounds _).2.2⟩)
    (fun _ hr => (h.shrink (c.maps hr)).jac_pos α)
    (fun _ hr => zero_le_one.trans (hq _ (c.maps hr)))
    (fun r hr => by simpa only [neg_div, neg_neg, Function.comp_apply] using
      (c.rate r hr).const_sub T)
    (fun _ hr => h.reverse_J c hr) (fun _ hr => h.reverse_q c hr)
  have hs := Flat.schwarzian (F := A 0) hz hf hδ a b L (fun r => schwarz X (s r) α)
    (fun r => -(dx X (s r) α * dx (dx (dx u)) (s r) (X (s r) α))) ca cb cl hl
    (fun _ hr => h.reverse_S c hr) (by simp [c.stop, h.initial_schwarz])
    (fun _ hr => h.reverse_D c hr) hU
  simpa only [A, c.start, c.stop, h.initial_jets.1, h.final.initial, one_mul, neg_sq] using hs

end RegularFlow
end DeGregorio

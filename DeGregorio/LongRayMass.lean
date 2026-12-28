module
public import DeGregorio.CompactRays
public import DeGregorio.CompactDensity
public import DeGregorio.RayAmplitude

/-! # Mass bounds on four consecutive periods -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


variable {f v : ℝ → ℝ} {H R z r ε : ℝ}

theorem four_periods (hf : SmoothDatum f) :
    (∫ s in (0:ℝ)..8*π, |f s|) = 4*(∫ s in (0:ℝ)..2*π, |f s|) := by
  have hp : Function.Periodic (fun x => |f x|) (2*π) := fun x => congrArg abs (hf.2 x)
  have h := hp.intervalIntegral_add_zsmul_eq (4 : ℤ) 0
    (fun x y => hf.1.continuous.abs.intervalIntegrable x y)
  norm_num [zsmul_eq_mul] at h
  rw [show (8:ℝ)*π = 4*(2*π) by ring]
  exact h

theorem long_mass (hf : SmoothDatum f) (hm : Boost.MassBound f z H) (hp : 0 ≤ H)
    (he : direction ε) (hr : r ∈ Ioc (0:ℝ) (8*π)) :
    (∫ s in (0:ℝ)..r, |oriented ε f z s|) ≤ 4*H*r*√r := by
  have hh := hr.1
  rcases le_total r (2*π) with hl|hl
  · exact (hm _ he r ⟨hr.1,hl⟩).trans (by
      linarith only [mul_nonneg (mul_nonneg hp hh.le) (sqrt_nonneg r)])
  have hg := oriented_data he hf z
  have hi := intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) hh.le hr.2
    (Eventually.of_forall fun x => abs_nonneg (oriented ε f z x))
    (hg.1.continuous.abs.intervalIntegrable (μ:=volume) 0 (8*π))
  rw [four_periods hg] at hi
  have hd := hm _ he (2*π) ⟨two_pi_pos,le_rfl⟩
  have hu := mul_le_mul hl (sqrt_le_sqrt hl) (sqrt_nonneg _) hh.le
  exact hi.trans ((mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hu hp)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem radial (hf : SmoothDatum f) (hm : Boost.MassBound f z H) (hp : 0 ≤ H)
    (he : direction ε) (hl : ∀ x, |f x| ≤ |x-z| * R) (hR : 0 ≤ R)
    (hv : Continuous v) (hn : ∀ r, 0 < r → 0 ≤ v r)
    (hz : ∀ r, 8*π < r → v r = 0)
    (hd : ∀ r, |v r| ≤ |oriented ε f z r|) :
    Scale.Compact v R (4*H) (8*π) := by
  have hu : |ε| = 1 := by rcases he with rfl|rfl <;> norm_num
  have hs (s : ℝ) (he : 0 ≤ s) : |v s| ≤ R*s := by
    refine (hd s).trans ?_
    rw [oriented,abs_mul,hu,one_mul]
    exact (hl _).trans_eq (by rw [add_sub_cancel_left,abs_mul,hu,one_mul,abs_of_nonneg he,mul_comm])
  refine ⟨hv,hn,hz,⟨R,hs⟩,fun r hr => le_min ?_ ?_⟩
  · have hh := intervalIntegral.integral_mono_on hr.1.le
      (hv.intervalIntegrable (μ:=volume) 0 r) (intervalIntegrable_const (c:=R*r))
      (fun s h => ((le_abs_self _).trans (hs s h.1)).trans (mul_le_mul_of_nonneg_left h.2 hR))
    rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hh
    exact hh.trans_eq (by ring)
  exact (intervalIntegral.integral_mono_on hr.1.le (hv.intervalIntegrable _ _)
    ((oriented_data he hf z).1.continuous.abs.intervalIntegrable _ _)
    (fun s _ => (le_abs_self _).trans (hd s))).trans (long_mass hf hm hp he hr)

end DeGregorio.Local

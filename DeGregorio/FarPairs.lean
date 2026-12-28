module
public import DeGregorio.TipLower
public import DeGregorio.LabelPrimitive
public import DeGregorio.MassBalance

/-! # One period of long pairs controls the square of the mass -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

variable {f : ℝ → ℝ} {B b : ℝ}

theorem long_pairs (hf : SmoothDatum f) :
    (∫ r in 2*π..4*π, mass f r) =
      Ray.mass (2*π) (positivePart f) * Ray.mass (2*π) (negativePart f) := by
  have hp : Function.Periodic (negativePart f) (2*π) :=
    fun x => by simp [negativePart,hf.2 x]
  have hh (x : ℝ) : (∫ r in 2*π..4*π, pair f r x) =
      positivePart f x * Ray.mass (2*π) (negativePart f) := by
    change (∫ r in 2*π..4*π, positivePart f x * negativePart f (x+r)) = _
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_add_left,
      show x+4*π = (x+2*π)+2*π by ring,hp.intervalIntegral_add_eq _ 0,zero_add]
    rfl
  have hc : Continuous (Function.uncurry (pair f)) := by
    have h := hf.1.continuous
    unfold Function.uncurry pair
    fun_prop
  unfold mass
  rw [Flow.rectangle_swap hc]
  simp_rw [hh,intervalIntegral.integral_mul_const]
  rfl

theorem ordered_pos (p : Profile f B) (hb : 0 < b) : 0 ≤ ordered f b := by
  rw [p.ordered_eq hb]
  exact integral_nonneg (fun r => div_nonneg (mass_nonneg ..) (by positivity))

theorem long_le (p : Profile f B) (hb : 0 < b) (hu : b ≤ 2*π) :
    (∫ r in 2*π..4*π, mass f r) ≤ (4*π)^4 * ordered f b := by
  have hp : 2*π ≤ 4*π := by linarith [pi_pos]
  have hi := (p.ordered_split two_pi_pos hp).1
  have h₁ : ordered f (2*π) ≤ ordered f b := by
    rw [(p.ordered_split hb hu).2]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg hu
      (fun _ _ => div_nonneg (mass_nonneg ..) (by positivity)))
  have h₂ : (∫ r in 2*π..4*π, mass f r/r^4) ≤ ordered f b :=
    le_trans (by rw [(p.ordered_split two_pi_pos hp).2]
                 exact le_add_of_nonneg_right (ordered_pos p (by positivity))) h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hp ((mass_cont p.diff.continuous).intervalIntegrable _ _)
    (hi.const_mul _) (fun r hr => ?_)
  have hr' := two_pi_pos.trans_le hr.1
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr'.le hr.2 4) (mass_nonneg f r)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact h₃

theorem square_mass (hf : SmoothDatum f) (hb : 0 < b) (hu : b ≤ 2*π) :
    Fisher.mass f ^2 ≤ 2 + 2*(2*π*Fourier.mean f)^2 + 8*(4*π)^4 * ordered f b := by
  obtain ⟨_,p⟩ := profile_of_smooth hf
  have hh := long_le p hb hu
  rw [long_pairs hf] at hh
  have he : 2*π*Fourier.mean f = (∫ x in (0:ℝ)..2*π, f x) := by
    rw [Fourier.mean_integral,← mul_assoc,mul_one_div_cancel two_pi_pos.ne',one_mul]
  obtain ⟨_,_,hs,hd⟩ := Ray.sign_masses hf.1.continuous
  rw [Fisher.mass,← hs,he,← hd]
  linarith only [hh,sq_nonneg (Ray.mass (2*π) (positivePart f)+
    Ray.mass (2*π) (negativePart f)-1)]

end DeGregorio.Material

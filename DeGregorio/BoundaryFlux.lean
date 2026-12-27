module
public import DeGregorio.OrderedPart

/-!
# The moving boundary of the ordered integral

The moving boundary sees the whole velocity. Replacing its secant by
the derivative is justified against the cubic mass estimate before
taking the limit.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace DeGregorio.Flux

def boundary (f u : ℝ → ℝ) (r : ℝ) :=
  ∫ x in (0 : ℝ)..2*π, pair f r x * (u (x+r) - u x) / r^4

theorem test_of_smooth {g : ℝ → ℝ} (h : SmoothDatum g) : ∃ P, Test g P := by
  let P := max (supNorm g) (supNorm (deriv g))
  have hb (x : ℝ) : |g x| ≤ P :=
    (supNorm_bound h.1.continuous h.2 x).trans (le_max_left _ _)
  exact ⟨P,h.1.continuous,h.2,(abs_nonneg _).trans (hb 0),hb,
    lip_of_deriv (contDiff_infty_iff_deriv.mp h.1).1
      (fun x => (supNorm_bound h.derivative.1.continuous h.derivative.2 x).trans
        (le_max_right _ _))⟩

theorem moment_bound {f g : ℝ → ℝ} {M : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ M) (r : ℝ) :
    |moment f g r| ≤ M * mass f r := by
  have hi := (pair_cont hf r).intervalIntegrable (μ := volume) 0 (2*π)
  have hm : Continuous (fun x => g x * pair f r x) := hg.mul (pair_cont hf r)
  rw [mass, ← intervalIntegral.integral_const_mul, moment]
  refine (intervalIntegral.abs_integral_le_integral_abs two_pi_pos.le).trans
    (intervalIntegral.integral_mono_on two_pi_pos.le
      (hm.abs.intervalIntegrable _ _) (hi.const_mul M) (fun x _ => ?_))
  rw [abs_mul, abs_of_nonneg (pair_nonneg f r x)]
  exact mul_le_mul_of_nonneg_right (hb x) (pair_nonneg f r x)

theorem boundary_eq (f u : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    boundary f u r = moment f (fun x => (u (x+r) - u x)/r) r / r^3 := by
  rw [boundary, moment, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _
  field_simp

namespace Profile
variable {f u : ℝ → ℝ} {B D P : ℝ} (h : Profile f B)
include h

theorem boundary_control (hu : Profile u D) (hq : Test (deriv u) P)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    |boundary f u r - mainTerm f (deriv u)| ≤ (D*massCost B + fluxCost P B)*r := by
  have hpos := hr.1
  let G := fun x => (u (x+r) - u x)/r
  have hc : Continuous G := by
    have hcu := hu.diff.continuous
    unfold G
    fun_prop
  have hm := moment_bound h.diff.continuous (hc.sub hq.cont) (hu.secant_error hr.1) r
  have he : moment f (G - deriv u) r = moment f G r - moment f (deriv u) r := by
    simp only [moment, Pi.sub_apply, sub_mul]
    exact intervalIntegral.integral_sub
      ((hc.mul (pair_cont h.diff.continuous r)).intervalIntegrable _ _)
      ((hq.cont.mul (pair_cont h.diff.continuous r)).intervalIntegrable _ _)
  rw [he] at hm
  have ht := h.weighted_flux hq hr.1 (hr.2.trans (by linarith [two_le_pi]))
  rw [boundary_eq f u hr.1, div_sub' (pow_pos hr.1 3).ne', abs_div,
    abs_of_pos (pow_pos hr.1 3), div_le_iff₀ (pow_pos hr.1 3),
    mul_comm (r^3) (mainTerm f (deriv u))]
  refine (abs_sub_le _ (moment f (deriv u) r) _).trans ?_
  refine (add_le_add (hm.trans (mul_le_mul_of_nonneg_left (h.small_mass hr)
    (mul_pos hu.pos hr.1).le)) ht).trans_eq ?_
  ring

theorem boundary_limit (hu : Profile u D) (hq : Test (deriv u) P) :
    Tendsto (boundary f u) (𝓝[>] 0) (𝓝 (mainTerm f (deriv u))) :=
  tendsto_linear (fun _ hr => h.boundary_control hu hq hr)

end Profile

theorem moving_boundary (f u : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (pf : Function.Periodic f (2*π)) (pu : Function.Periodic u (2*π)) :
    let γ := fun a : ℝ =>
      if a ∈ Ico 0 (2*π) ∧ f a = 0 then max (-deriv f a) 0 else 0
    Summable (fun a => deriv u a * γ a ^ 2) ∧
    Tendsto (fun η : ℝ => ∫ x in (0 : ℝ)..2*π,
      max (f x) 0 * max (-f (x+η)) 0 * (u (x+η) - u x) / η^4)
      (𝓝[>] 0) (𝓝 ((∑' a, deriv u a * γ a ^ 2)/6)) := by
  obtain ⟨B,h⟩ := profile_of_smooth (f := f) ⟨hf,pf⟩
  obtain ⟨D,hd⟩ := profile_of_smooth (f := u) ⟨hu,pu⟩
  obtain ⟨P,hp⟩ := test_of_smooth (SmoothDatum.derivative (f := u) ⟨hu,pu⟩)
  exact ⟨h.coefficients hp, h.boundary_limit hd hp⟩

end DeGregorio.Flux

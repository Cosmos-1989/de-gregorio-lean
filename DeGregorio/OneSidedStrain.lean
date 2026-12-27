module
public import DeGregorio.CompactPotential
public import DeGregorio.PrincipalCalculus

/-! # Identifying the one-sided density with a strain difference -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def strain (f : ℝ → ℝ) (x : ℝ) := (-π⁻¹) * transform f x

def oneIntegrand (f g : ℝ → ℝ) (x : ℝ) :=
  f x / x^2 * (g x - (∫ z in (0:ℝ)..x, g z) / x)

namespace Compact
variable {f : ℝ → ℝ} {R L : ℝ} (h : Compact f R L)
include h

theorem strain_pv (x : ℝ) : Ray.IsPV (fun z => -f z / (π*(x-z))) x (strain f x) := by
  apply ((h.hilbert_pv x).scale (-π⁻¹)).congr
  intro z _ _
  rw [div_eq_mul_inv,mul_inv]
  ring

theorem log_pv (x r : ℝ) :
    Ray.IsPV (fun z => f z * log (x-z)) r (pot f 0 R x) := by
  have he := Ray.IsPV.regular (h.ray_int (g := fun z => log (x-z)) (log_int h.cont x 0 R)) r
  rw [h.ray_rep (fun z => log (x-z))] at he
  exact he

theorem kernel_pv {x : ℝ} (hx : 0 < x) :
    Ray.IsPV (fun z => f z * Ray.rawOne x z) x
      (-1/x^2 * (transform f x - 1/x * ∫ u in (0:ℝ)..x, transform f u)) := by
  rw [h.potential hx.le]
  apply (((h.hilbert_pv x).sub (((h.log_pv x x).sub (h.log_pv 0 x)).scale (1/x))).scale
    (-1/x^2)).congr
  intro z hz he
  rw [Ray.rawOne,log_div (abs_ne_zero.mpr (sub_ne_zero.mpr he.symm)) hz.ne',
    log_abs,zero_sub,log_neg_eq_log,one_div (x-z)]
  ring

theorem one_eq {x y : ℝ} (hx : 0 < x) (hi : Ray.IsPV (fun z => f z * Ray.rawOne x z) x y) :
    oneIntegrand f (strain f) x = π⁻¹ * (f x * y) := by
  rw [hi.unique (h.kernel_pv hx),oneIntegrand]
  unfold strain
  rw [intervalIntegral.integral_const_mul]
  ring

theorem one_integral {g : ℝ → ℝ} (hg : ∀ x : ℝ, 0 < x →
    Ray.IsPV (fun z => f z * Ray.rawOne x z) x (g x))
    (hi : IntegrableOn (fun x => f x * g x) (Ioi 0)) :
    IntegrableOn (oneIntegrand f (strain f)) (Ioi 0) ∧
    2 * π * (∫ x in Ioi (0:ℝ), oneIntegrand f (strain f) x) =
      2 * ∫ x in Ioi (0:ℝ), f x * g x := by
  have he : oneIntegrand f (strain f) =ᵐ[Ray.ray] fun x => π⁻¹ * (f x * g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact h.one_eq hx (hg x hx)
  refine ⟨(integrable_congr he).mpr (hi.integrable.const_mul _),?_⟩
  rw [integral_congr_ae he,integral_const_mul, ← mul_assoc,mul_inv_cancel_right₀ pi_ne_zero]

end Compact
end DeGregorio.Line

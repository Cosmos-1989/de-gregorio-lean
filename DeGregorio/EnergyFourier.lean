module
public import DeGregorio.LogPlane
public import DeGregorio.CosineCorrelation
public import DeGregorio.EnergySymbol

/-!
# The Fourier representation of the actual ray energy

The positive integrand of the interchange includes the factor
1 - cos. Integrating in frequency first recovers the shift energy.
Integrating in displacement first recovers the half-integer sum.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Spectral
open Ray

def spectrum (F : ℝ → ℝ) (ξ : ℝ) := Symbol.mu (angular ξ) * power F ξ

def bridge (F : ℝ → ℝ) (h ξ : ℝ) := 4 * power F ξ * symbolRow (angular ξ) h

theorem bridge_nonneg (F : ℝ → ℝ) (h ξ : ℝ) : 0 ≤ bridge F h ξ :=
  mul_nonneg (mul_nonneg (by norm_num) (power_nonneg _ _)) (row_nonneg _ _)

theorem bridge_second (F : ℝ → ℝ) (ξ : ℝ) :
    (∫ h in Ioi (0:ℝ), bridge F h ξ) = spectrum F ξ := by
  unfold bridge spectrum
  rw [integral_const_mul,← symbol_eval]
  ring

variable {F G : ℝ → ℝ} (s : Signal F G)
include s

theorem bridge_meas : Measurable (Function.uncurry (bridge F)) := by
  have hp := (power_cont s.profile.integrable).measurable
  have hk := Ray.k_measurable
  unfold Function.uncurry bridge symbolRow angular
  fun_prop

theorem row_int (h : ℝ) : Integrable (bridge F h) := by
  have hi := power_int s
  have he : bridge F h = fun ξ => (4 * k h) * (power F ξ - power F ξ * cos (angular ξ * h)) := by
    funext ξ
    rw [bridge,symbolRow]
    ring
  rw [he]
  exact (hi.sub (cosine_int hi h)).const_mul _

theorem bridge_first (h : ℝ) : (∫ ξ, bridge F h ξ) = 2 * byShift F h := by
  have he : bridge F h = fun ξ => (4 * k h) * (power F ξ * (1 - cos (angular ξ * h))) := by
    funext ξ
    rw [bridge,symbolRow]
    ring
  rw [he,integral_const_mul,← loss_formula s,byShift,shift_corr s.profile,loss]
  ring

theorem bridge_int : Integrable (Function.uncurry (bridge F)) (ray.prod volume) := by
  refine (integrable_prod_iff (bridge_meas s).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun h => row_int s h,?_⟩
  change Integrable (fun h => ∫ ξ, ‖bridge F h ξ‖) ray
  simp only [norm_eq_abs,abs_of_nonneg (bridge_nonneg _ _ _),bridge_first s]
  exact (s.shift.1.const_mul _).integrableOn

theorem energy_formula :
    D F ≠ ⊤ ∧ Integrable (spectrum F) ∧ (D F).toReal = ∫ ξ, spectrum F ξ := by
  have hi := bridge_int s
  have hj := hi.integral_prod_right
  have he := integral_integral_swap hi
  simp only [Function.uncurry_apply_pair,ray,bridge_second,bridge_first s,integral_const_mul] at hj he
  refine ⟨(sobolev_control _ _ s.profile.square s.derivative.cont s.derivative.square
    s.equation).1,hj,?_⟩
  exact s.shift.2.trans he

end DeGregorio.Spectral

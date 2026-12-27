module
public import DeGregorio.RayCorrelation

/-!
# Moving one derivative to each factor

For the half translation energy, the second derivative is exactly
the autocorrelation of the first derivative. This avoids taking
a second derivative of a one-sided density.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Ray

def loss (F : ℝ → ℝ) (h : ℝ) := corr F F 0 - corr F F h

structure Signal (F G : ℝ → ℝ) : Prop where
  profile : Decay F
  derivative : Decay G
  equation : ∀ x, HasDerivAt F (G x) x

theorem Admissible.signal {α : ℝ} {n : ℝ → ℝ} (h : Admissible α n) :
    Signal (profile α n) (gradient α n) :=
  ⟨h.primitive,h.derivative,profile_deriv _ h.cont⟩

theorem corr_add {F G H X : ℝ → ℝ} {α : ℝ}
    (f : Decay F) (g : Decay G) (d : Decay H) (hx : ∀ t, X t = G t + α*H t) (h : ℝ) :
    corr F X h = corr F G h + α*corr F H h := by
  have he (t : ℝ) : F t * X (t+h) = F t * G (t+h) + α * (F t * H (t+h)) := by
    rw [hx]
    ring
  unfold corr
  simp_rw [he]
  rw [integral_add (f.cross_integrable g h) ((f.cross_integrable d h).const_mul α),
    integral_const_mul]

namespace Signal
variable {F G : ℝ → ℝ} (s : Signal F G)
include s

theorem cross_odd (h : ℝ) : corr F G h = -corr G F h := by
  have he := s.profile.corr_deriv s.profile s.derivative s.equation
  have hw := (he (-h)).comp h (hasDerivAt_id' h).neg
  have hu : (corr F F ∘ fun x => -x) = corr F F := funext (corr_symm F F)
  change HasDerivAt (corr F F ∘ fun x => -x) (corr F G (-h) * -1) h at hw
  rw [hu,corr_symm,mul_neg_one] at hw
  exact (he h).unique hw

theorem cross_zero : corr G F 0 = 0 := by
  have h := s.cross_odd 0
  have he := corr_symm F G 0
  rw [neg_zero] at he
  linarith only [h,he]

theorem loss_deriv (h : ℝ) : HasDerivAt (loss F) (corr G F h) h := by
  refine ((s.profile.corr_deriv s.profile s.derivative s.equation h).const_sub
    (corr F F 0)).congr_deriv ?_
  rw [s.cross_odd,neg_neg]

theorem loss_second (h : ℝ) : HasDerivAt (corr G F) (corr G G h) h :=
  s.derivative.corr_deriv s.profile s.derivative s.equation h

theorem corr_drive {X : ℝ → ℝ} {α : ℝ} (x : Decay X) (hx : ∀ t, X t = G t + α*F t)
    (h : ℝ) : corr X X h = corr G G h + α^2 * corr F F h := by
  rw [corr_add x s.derivative s.profile hx, ← corr_symm G X, ← corr_symm F X,
    corr_add s.derivative s.derivative s.profile hx, corr_add s.profile s.derivative s.profile hx,
    corr_symm G G, corr_symm G F, corr_symm F G, corr_symm F F, s.cross_odd]
  ring

theorem loss_nonneg (h : ℝ) : 0 ≤ loss F h := by
  have he := shift_nonneg F h
  rw [shift_corr s.profile] at he
  exact nonneg_of_mul_nonneg_right he (by norm_num)

theorem loss_order (h : ℝ) :
    |loss F h| ≤ h^2 * ((∫ t, G t^2) / 2) := by
  have he := shift_h1 s.profile.square s.derivative.cont s.derivative.square s.equation h
  rw [shift_corr s.profile] at he
  rw [abs_of_nonneg (s.loss_nonneg _),loss]
  linarith only [he]

theorem cross_order : ∃ M : ℝ, ∀ h, |corr G F h| ≤ M * |h| := by
  obtain ⟨K,hK⟩ := s.derivative.corr_bound s.derivative
  refine ⟨K, fun h => ?_⟩
  have hh := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := corr G F) (fun z _ => (s.loss_second z).differentiableAt)
    (C := K) (fun z _ => by rw [(s.loss_second z).deriv,norm_eq_abs]; exact hK z)
    (mem_univ 0) (mem_univ h)
  simpa only [s.cross_zero,sub_zero,norm_eq_abs] using hh

end Signal
end DeGregorio.Ray

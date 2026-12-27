module
public import DeGregorio.WindowPoint
public import DeGregorio.BoundedRays

/-!
# Signed primitive estimate at every radius

Both orientations are covered by taking f on the corresponding ray.
In the logarithmic variable only the half-line ending at log y is used.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Window
open Ray

variable {f : ℝ → ℝ} {R : ℝ}

theorem linear_bounds (hr : 0 ≤ R) (hb : ∀ r, 0 ≤ r → |f r| ≤ R*r) (t : ℝ) :
    |profile (3/2) f t| ≤ R*exp (t/2) ∧
    |gradient (3/2) f t| ≤ 3*(R*exp (t/2)) := by
  have he := profile_bound (α := 3/2) (n := f) (t := t) (M := R*exp t)
    (fun x hx => (hb x hx.1).trans (mul_le_mul_of_nonneg_left hx.2 hr))
  rw [mul_assoc,← exp_add,show t+(1-3/2)*t = t/2 by ring] at he
  refine ⟨he.1,?_⟩
  rw [gradient]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  linarith only [he.1,he.2,show 0 ≤ R*exp (t/2) by positivity]

theorem primitive_growth (f : ℝ → ℝ) (hf : Continuous f) {P R : ℝ}
    (hp : ∀ r, |f r| ≤ P) (hr : 0 ≤ R) (hb : ∀ r, 0 ≤ r → |f r| ≤ R*r)
    {y : ℝ} (hy : 0 < y) :
    let F := Ray.profile (3/2) f
    Ray.D F ≠ ⊤ ∧
    |∫ r in (0:ℝ)..y, f r| ≤
      (4 + 3*exp 1*(1+2*log (1+R*√y))*√(Ray.D F).toReal) * (y*√y) := by
  intro F
  have ha := bounded_profile (P := max P R) hf
    (fun r => (hp r).trans (le_max_left _ _))
    (fun r h => (hb r h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h))
  have he : |F (log y)| ≤ 4 + 3*exp 1*(1+2*log (1+R*√y))*√(D F).toReal := by
    refine evaluation (profile_cont _ hf) ha.finite (by positivity) ?_ ?_
    · intro t _
      refine (linear_bounds hr hb t).1.trans_eq ?_
      rw [show √y = exp (log y/2) by rw [exp_half,exp_log hy],
        mul_assoc,← exp_add,show log y/2 + (t-log y)/2=t/2 by ring]
    intro t ht
    have hd := profile_deriv (3/2) hf t
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.deriv]
    refine (linear_bounds hr hb t).2.trans ?_
    rw [show √y = exp (log y/2) by rw [exp_half,exp_log hy]]
    gcongr
  have hv : y^(3/2:ℝ) = y*√y := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num,rpow_add hy,rpow_one,sqrt_eq_rpow]
  dsimp only [F,profile] at he
  rw [exp_log hy,hv,abs_div,abs_of_pos (by positivity : 0 < y*√y)] at he
  exact ⟨ha.finite,(div_le_iff₀ (by positivity)).mp he⟩

end DeGregorio.Window

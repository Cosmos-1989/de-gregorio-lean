module
public import DeGregorio.OffDiagonal
public import DeGregorio.BoundedRays

/-! # Signed equality, separated inequality and off-diagonal cost -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

theorem signed_identity (f g : ℝ → ℝ) {P Q : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ P) (bg : ∀ x, |g x| ≤ Q)
    (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) (lg : ∀ x, 0 ≤ x → |g x| ≤ Q*x) :
    let F := Ray.profile (3/2) f
    let G := Ray.profile (3/2) g
    let K := fun r s : ℝ => (log (1+r/s)-r/(r+s))/r^3
    let W := fun r s : ℝ => √(r*s)/(r+s)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let J := fun r s => 8/(r+s)^3 - 2*(3/4)*(K r s + K s r)
    let H := fun x y => 8*W (exp x) (exp y)^3 + 6*W (exp x) (exp y)
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * J z.1 z.2) μ ∧
    Integrable (fun z : ℝ × ℝ => deriv F z.1 * deriv G z.2 * H z.1 z.2) ν ∧
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * J z.1 z.2 ∂μ) =
      ∫ z : ℝ × ℝ, deriv F z.1 * deriv G z.2 * H z.1 z.2 ∂ν := by
  intro F G K W μ ν J H
  have a := Ray.bounded_profile hf bf lf
  have b := Ray.bounded_profile hg bg lg
  have df : deriv (Ray.profile (3/2) f) = grad f :=
    funext fun x => (Ray.profile_deriv (3/2) hf x).deriv
  have dg : deriv (Ray.profile (3/2) g) = grad g :=
    funext fun x => (Ray.profile_deriv (3/2) hg x).deriv
  have he : J = mixed (3/4) 0 := by
    funext r s
    simp only [J,mixed,cubic,offset,dual,add_zero,div_eq_mul_inv,one_mul]
    rfl
  have hk : H = comparison (3/4) 0 := by
    funext x y
    simp only [H,W,comparison,base,Mixed.W,add_zero,show (9:ℝ)-4*(3/4)=6 by norm_num]
  unfold F G
  rw [he,hk,df,dg]
  exact ⟨(mixed_kernel _ le_rfl).integral a b,
    (comparison_control _ le_rfl).integral a.derivative.integrable b.derivative.integrable,
    signed_transfer a b⟩

theorem shifted_bound (f g : ℝ → ℝ) {P Q : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ P) (bg : ∀ x, |g x| ≤ Q)
    (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) (lg : ∀ x, 0 ≤ x → |g x| ≤ Q*x)
    (nf : ∀ x, 0 < x → 0 ≤ f x) (ng : ∀ x, 0 < x → 0 ≤ g x) {h : ℝ} (hh : 0 ≤ h) :
    let F := Ray.profile (3/2) f
    let G := Ray.profile (3/2) g
    let K := fun r s : ℝ => (log (1+r/s)-r/(r+s))/r^3
    let W := fun r s : ℝ => √(r*s)/(r+s+h)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let ν := (volume : Measure ℝ).prod (volume : Measure ℝ)
    let J := fun r s => 8/(r+s+h)^3 - 2*(99/100)*(K r (s+h) + K s (r+h))
    let H := fun x y => 8*W (exp x) (exp y)^3 + (9-4*(99/100))*W (exp x) (exp y)
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 * J z.1 z.2) μ ∧
    Integrable (fun z : ℝ × ℝ => deriv F z.1 * deriv G z.2 * H z.1 z.2) ν ∧
    (∫ z : ℝ × ℝ, f z.1 * g z.2 * J z.1 z.2 ∂μ) ≤
      ∫ z : ℝ × ℝ, deriv F z.1 * deriv G z.2 * H z.1 z.2 ∂ν := by
  intro F G K W μ ν J H
  have a := Ray.bounded_profile hf bf lf
  have b := Ray.bounded_profile hg bg lg
  have df : deriv (Ray.profile (3/2) f) = grad f :=
    funext fun x => (Ray.profile_deriv (3/2) hf x).deriv
  have dg : deriv (Ray.profile (3/2) g) = grad g :=
    funext fun x => (Ray.profile_deriv (3/2) hg x).deriv
  have he : J = mixed (99/100) h := by
    funext r s
    simp only [J,mixed,cubic,offset,dual,div_eq_mul_inv,one_mul]
    rfl
  unfold F G
  rw [he,df,dg]
  exact ⟨(mixed_kernel _ hh).integral a b,
    (comparison_control (99/100) hh).integral a.derivative.integrable b.derivative.integrable,
    separated_transfer hh a b nf ng⟩

theorem absolute_cost (f g : ℝ → ℝ) {P Q : ℝ} (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ P) (bg : ∀ x, |g x| ≤ Q)
    (lf : ∀ x, 0 ≤ x → |f x| ≤ P*x) (lg : ∀ x, 0 ≤ x → |g x| ≤ Q*x)
    (nf : ∀ x, 0 < x → 0 ≤ f x) (ng : ∀ x, 0 < x → 0 ≤ g x) {h : ℝ} (hh : 0 ≤ h) :
    let F := Ray.profile (3/2) f
    let G := Ray.profile (3/2) g
    let A := fun (v : ℝ → ℝ) (k ξ : ℝ) =>
      ∫ t, deriv v t * ((ξ * exp t) ^ (k/2) * exp (-(ξ * exp t)))
    let C := fun k => ∫ ξ in Ioi (0:ℝ),
      exp (-ξ*h) * |A F k ξ| * |A G k ξ| / (Real.Gamma k * ξ)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 / (z.1*z.2*(z.1+z.2+h))) μ ∧
    8*C 3 + (9-4*(99/100))*C 1 ≤
      44 * ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f r * g s / (r*s*(r+s+h)) := by
  have a := Ray.bounded_profile hf bf lf
  have b := Ray.bounded_profile hg bg lg
  have df : deriv (Ray.profile (3/2) f) = grad f :=
    funext fun x => (Ray.profile_deriv (3/2) hf x).deriv
  have dg : deriv (Ray.profile (3/2) g) = grad g :=
    funext fun x => (Ray.profile_deriv (3/2) hg x).deriv
  dsimp only
  rw [df,dg]
  exact ⟨(off_integral hh a b).1,off_diagonal hh a b nf ng⟩

end DeGregorio.Mixed

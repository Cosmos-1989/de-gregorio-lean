module
public import DeGregorio.FlowArcs
public import DeGregorio.FlatData

/-! # Preservation of an infinite-order zero under the true flow -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flat

open scoped ContDiff

variable {f g : ℝ → ℝ} {z : ℝ}

theorem Vanishes.mul (h : Vanishes f z) (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) : Vanishes (f*g) z := by
  intro k
  rw [iteratedDeriv_mul (hf.of_le (by simp)) (hg.of_le (by simp))]
  apply Finset.sum_eq_zero
  intro i _
  rw [h i,mul_zero,zero_mul]

theorem Vanishes.of_mul (h : Vanishes (f*g) z) (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : g z ≠ 0) : Vanishes f z := by
  have hv := h.mul (hf.mul hg) (hg.inv hz)
  have eq : f =ᶠ[𝓝 z] f*g*g⁻¹ := by
    filter_upwards [hg.continuousAt.eventually_ne hz] with x hx
    simp [hx]
  intro n
  exact (eq.iteratedDeriv_eq n).trans (hv n)

theorem Vanishes.of_comp (h : Vanishes (f ∘ g) z) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hz : deriv g z ≠ 0) : Vanishes f (g z) := by
  intro k
  induction k generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    exact h.zero
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have d := contDiff_infty_iff_deriv.mp hf
    have e := contDiff_infty_iff_deriv.mp hg
    have hv := h.next
    have he : deriv (f ∘ g) = (deriv f ∘ g) * deriv g := funext fun x =>
      (((d.1 (g x)).hasDerivAt).comp x ((e.1 x).hasDerivAt)).deriv
    rw [he] at hv
    exact ih (hv.of_mul (d.2.comp hg).contDiffAt e.2.contDiffAt hz) d.2

theorem Vanishes.negative (h : Vanishes f z) (hf : ContDiff ℝ ∞ f) :
    Vanishes (fun x => - f x) z := by
  have e := h.mul hf.contDiffAt (contDiffAt_const (c:=(-1:ℝ)))
  simpa only [show f * (fun _ => (-1:ℝ)) = (fun x => -f x) by funext x; simp] using e

theorem advected {w u X : Field} {T : ℝ} (h : RegularFlow w u X T) (x : ℝ)
    (hv : Vanishes (w 0) x) : Vanishes (w T) (X T x) := by
  have e : w T ∘ X T = w 0 * dx X T := funext h.advect
  have h₁ : Vanishes (w T ∘ X T) x := by
    rw [e]
    exact hv.mul (h.first.hw.space 0).contDiffAt (h.final.smooth.space_smooth.space T).contDiffAt
  exact h₁.of_comp (h.final.hw.space T) (h.final.smooth.space T) (h.jac_pos x).ne'

end DeGregorio.Flat

module
public import DeGregorio.LaplaceCost

/-! # The off-diagonal cost estimate of Section 10, with constant 44 -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Mixed

def offKernel (h r s : ℝ) := 1 / (r*s*(r+s+h))

def off (f g : ℝ → ℝ) (h : ℝ) :=
  ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ), f r * g s / (r*s*(r+s+h))

def grad (f : ℝ → ℝ) := Ray.gradient (3/2) f
def input (f : ℝ → ℝ) := Ray.transformed (3/2) f

variable {h : ℝ} {f g : ℝ → ℝ}

theorem off_lifted (h : ℝ) : lifted (offKernel h) = base h := by
  funext x y
  rw [lifted,mass_eq,offKernel,base,W]
  field_simp

theorem off_integral (hh : 0 ≤ h) (hf : Ray.Admissible (3/2) f)
    (hg : Ray.Admissible (3/2) g) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2 / (z.1*z.2*(z.1+z.2+h))) Ray.quadrant ∧
      off f g h = pairing (input f) (input g) (base h) := by
  have hm : Measurable (Function.uncurry (offKernel h)) := by unfold Function.uncurry offKernel; fun_prop
  obtain ⟨hi,he⟩ := density_change hf hg hm (by rw [off_lifted]; exact base_control hh)
  rw [off_lifted,physical,integral_prod _ hi] at he
  unfold tensor offKernel at hi he
  simp only [div_eq_mul_inv,one_mul] at hi he
  simp only [off,input,div_eq_mul_inv]
  exact ⟨hi,he⟩

theorem absolute_pair (hh : 0 ≤ h) (hf : Ray.Admissible (3/2) f)
    (hg : Ray.Admissible (3/2) g) (hF : ∀ r, 0 < r → 0 ≤ f r) (hG : ∀ r, 0 < r → 0 ≤ g r) :
    pairing (fun t => |grad f t|) (fun t => |grad g t|) (base h) ≤
      (5/2)^2 * off f g h := by
  have ha := one_cost hh hf.derivative.integrable.abs (fun t => abs_nonneg _) hg hG
  have hb := one_cost hh hg.value.integrable (input_nonneg hG) hf hF
  rw [base_pair_symm (Ray.transformed _ g),base_pair_symm (Ray.transformed _ g)] at hb
  rw [(off_integral hh hf hg).2]
  unfold input grad
  linarith only [ha,hb]

theorem off_diagonal (hh : 0 ≤ h) (hf : Ray.Admissible (3/2) f)
    (hg : Ray.Admissible (3/2) g) (hF : ∀ r, 0 < r → 0 ≤ f r) (hG : ∀ r, 0 < r → 0 ≤ g r) :
    bill (grad f) (grad g) h ≤ 44 * off f g h := by
  have hi := bill_le hf.derivative hg.derivative hh
  have hj := absolute_pair hh hf hg hF hG
  unfold grad at hj ⊢
  linarith only [hi,hj]

end DeGregorio.Mixed

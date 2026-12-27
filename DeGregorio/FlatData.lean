module
public import DeGregorio.ThetaCost

/-!
# Flat initial data

Repeated use of the mean value theorem suffices for the Taylor bound.
Every order has a single uniform bound over the whole period.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio.Flat

def Vanishes (f : ℝ → ℝ) (z : ℝ) : Prop := ∀ n, iteratedDeriv n f z = 0

theorem Vanishes.next {f : ℝ → ℝ} {z : ℝ} (h : Vanishes f z) : Vanishes (deriv f) z :=
  fun n => by rw [← iteratedDeriv_succ']; exact h _

theorem Vanishes.zero {f : ℝ → ℝ} {z : ℝ} (h : Vanishes f z) : f z = 0 := by
  simpa only [iteratedDeriv_zero] using h 0

theorem jet_bound {f : ℝ → ℝ} (hf : SmoothDatum f) (x : ℝ) : |f x| ≤ supNorm f :=
  supNorm_bound hf.1.continuous hf.2 x

theorem distance_bound {f : ℝ → ℝ} (hf : SmoothDatum f) {a b B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ x ∈ Icc a b, |deriv f x| ≤ B) {z x : ℝ}
    (hz : z ∈ Icc a b) (hx : x ∈ Icc a b) : |f x - f z| ≤ B * (b-a) := by
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := B) (fun y _ => (contDiff_infty_iff_deriv.mp hf.1).1 y)
    (fun y hy => (norm_eq_abs _).le.trans (hd y hy)) hz hx
  simp only [norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩) hb)

theorem flat_power {f : ℝ → ℝ} (hf : SmoothDatum f) {a b z M : ℝ} (hv : Vanishes f z)
    (hz : z ∈ Icc a b) (hm : 0 ≤ M) (n : ℕ) (hn : supNorm (iteratedDeriv n f) ≤ M) :
    ∀ x ∈ Icc a b, |f x| ≤ M * (b-a)^n := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, mul_one, iteratedDeriv_zero] at hn ⊢
    exact fun x _ => (jet_bound hf x).trans hn
  | succ n ih =>
    rw [iteratedDeriv_succ'] at hn
    have hd := ih hf.derivative hv.next hn
    have hl := sub_nonneg.mpr (hz.1.trans hz.2)
    intro x hx
    have he := distance_bound hf (by positivity) hd hz hx
    rwa [hv.zero, sub_zero, mul_assoc, ← pow_succ] at he

def flatConstant (f : ℝ → ℝ) (n : ℕ) :=
  max 0 (max (supNorm (iteratedDeriv n f))
    (max (supNorm (iteratedDeriv n (deriv f))) (supNorm (iteratedDeriv n (deriv (deriv f))))))

theorem flat_bounds {w : Field} (hw : SmoothDatum (w 0)) {a b z : ℝ}
    (hz : z ∈ Icc a b) (hv : Vanishes (w 0) z) :
    FlatBounds w a b (flatConstant (w 0) 300) := by
  have hm : 0 ≤ flatConstant (w 0) 300 := le_max_left _ _
  exact ⟨hm, flat_power hw hv hz hm 300 (le_max_of_le_right (le_max_left _ _)),
    flat_power hw.derivative hv.next hz hm 300 (le_max_of_le_right
      (le_max_of_le_right (le_max_left _ _))),
    flat_power hw.derivative.derivative hv.next.next hz hm 300 (le_max_of_le_right
      (le_max_of_le_right (le_max_right _ _)))⟩

end DeGregorio.Flat

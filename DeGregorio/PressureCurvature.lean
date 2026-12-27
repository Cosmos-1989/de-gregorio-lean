module
public import DeGregorio.PressureTails

/-!
# Curvature for the odd-weight pressure (Lemma 2.1)

Let Aₙ and Bₙ be the real and imaginary parts of the velocity coefficient
of positive frequency n. We allow an arbitrary constant mode. No truncation
or assumption about the sign or the zeros of vorticity is used.
-/

@[expose] public section
noncomputable section
open Real
namespace DeGregorio.Pressure

def phaseRe (A B : ℕ → ℝ) : Modes := fun n x => A n * cos (n * x) - B n * sin (n * x)
def phaseIm (A B : ℕ → ℝ) : Modes := fun n x => A n * sin (n * x) + B n * cos (n * x)

theorem rotate (A B : ℕ → ℝ) (h : Summable (fun n : ℕ =>
    (1 + (n : ℝ)) ^ 2 * (|A n| + |B n|))) :
    Rotation (phaseRe A B) (phaseIm A B) (fun n => 2 * (|A n| + |B n|)) := by
  constructor
  · exact (h.mul_left 2).congr (fun n => by dsimp only [envelope]; ring)
  · intro x n
    have hs (a : ℝ) : |a * sin (n * x)| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    have hc (a : ℝ) : |a * cos (n * x)| ≤ |a| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    unfold phaseRe phaseIm
    refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
    linarith only [hs (A n), hs (B n), hc (A n), hc (B n)]
  · intro n x
    have dθ := (hasDerivAt_id' x).const_mul (n : ℝ)
    unfold phaseRe phaseIm
    convert (dθ.cos.const_mul (A n)).fun_sub (dθ.sin.const_mul (B n)) using 1
    ring
  · intro n x
    have dθ := (hasDerivAt_id' x).const_mul (n : ℝ)
    unfold phaseRe phaseIm
    convert (dθ.sin.const_mul (A n)).fun_add (dθ.cos.const_mul (B n)) using 1
    ring

def velocity (a : Modes) (x : ℝ) := 2 * ∑' n, a n x

theorem Rotation.du {a b : Modes} {c : ℕ → ℝ} (h : Rotation a b c) (x : ℝ) :
    HasDerivAt (velocity a) (strainField b x) x := by
  have hd := hasDerivAt_tsum (g := a) (g' := fun (n : ℕ) y => -((n : ℝ) * b n y))
    (y₀ := 0) h.weight (fun n y => by simpa only [neg_mul] using h.re n y)
    (fun n y => by rw [norm_neg]; exact (h.one y n).2.1) (h.unweighted 0).1 x
  simpa only [strainField, tsum_neg, neg_mul, mul_neg] using! hd.const_mul 2

/-- Pressure curvature in the paper's normalization. The summation
index k here stands for k+1 in the odd-weight sum in the paper. -/
theorem pressure_curvature (A B : ℕ → ℝ) (m x : ℝ)
    (h : Summable (fun n : ℕ => (1 + (n : ℝ)) ^ 2 * (|A n| + |B n|))) :
    let a := fun (n : ℕ) (y : ℝ) => A n * cos (n * y) - B n * sin (n * y)
    let b := fun (n : ℕ) (y : ℝ) => A n * sin (n * y) + B n * cos (n * y)
    let u := fun y => 2 * ∑' n, a n y
    let q := fun y => -2 * ∑' n : ℕ, (n : ℝ) * b n y
    let w := fun y => m - 2 * ∑' n : ℕ, (n : ℝ) * a n y
    let p := fun (y : ℝ) (k : ℕ) => 2 * (2 * (k : ℝ) + 1) *
      ((∑' n : ℕ, if k < n then a n y else 0) ^ 2 +
       (∑' n : ℕ, if k < n then b n y else 0) ^ 2)
    let P := fun y => ∑' k, p y k
    let L := deriv (deriv P) x + (deriv q x ^ 2 + deriv w x ^ 2) / 2
    Summable (p x) ∧ HasDerivAt u (q x) x ∧ DifferentiableAt ℝ q x ∧
    DifferentiableAt ℝ w x ∧ DifferentiableAt ℝ P x ∧ DifferentiableAt ℝ (deriv P) x ∧
    0 ≤ P x ∧ q x ^ 2 / 3 ≤ L ∧ deriv P x ^ 2 ≤ 2 / 3 * P x * L := by
  have hr := rotate A B h
  have hs := (odd_formula (hr.unweighted x).1 (hr.unweighted x).2
    (.of_norm_bounded hr.majorant (fun z => (hr.pair x z).1))).1
  refine ⟨hs, hr.du x, (hr.dq x).differentiableAt, (hr.dw m x).differentiableAt, ?_⟩
  have e := hr.tails
  have hx : DifferentiableAt ℝ (oddPressure (phaseRe A B) (phaseIm A B)) x ∧
      DifferentiableAt ℝ (deriv (oddPressure (phaseRe A B) (phaseIm A B))) x := by
    rw [e]
    exact ⟨(hr.first x).differentiableAt, (hr.second x).differentiableAt⟩
  have hy := hr.curvature m x
  dsimp only at hy
  rw [← e] at hy
  exact ⟨hx.1, hx.2, hy⟩

end DeGregorio.Pressure

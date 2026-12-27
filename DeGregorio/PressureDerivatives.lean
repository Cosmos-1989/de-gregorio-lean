module
public import DeGregorio.PressureBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differentiation of the pressure series

The fields a and b can be any real and imaginary parts satisfying the
rotation equations. Uniform bounds for both differentiations are obtained
from the same single weighted summability hypothesis.
-/

@[expose] public section
noncomputable section
namespace DeGregorio.Pressure

abbrev Modes := ℕ → ℝ → ℝ
def atPoint (a : Modes) (x : ℝ) (n : ℕ) := a n x
def pressure (a b : Modes) (x : ℝ) := ∑' z, P₀ (atPoint a x) (atPoint b x) z
def strainField (b : Modes) (x : ℝ) := -2 * ∑' n : ℕ, (n : ℝ) * b n x
def vorticity (m : ℝ) (a : Modes) (x : ℝ) := m - 2 * ∑' n : ℕ, (n : ℝ) * a n x

structure Rotation (a b : Modes) (c : ℕ → ℝ) : Prop where
  weight : Summable (envelope c)
  bound : ∀ x n, |a n x| + |b n x| ≤ c n
  re : ∀ n x, HasDerivAt (a n) (-(n : ℝ) * b n x) x
  im : ∀ n x, HasDerivAt (b n) ((n : ℝ) * a n x) x

variable {a b : Modes} {c : ℕ → ℝ} (h : Rotation a b c)

namespace Rotation
include h

theorem majorant : Summable (tensor c) :=
  tensor_summable (fun n => le_trans (by positivity) (h.bound 0 n)) h.weight

theorem pair (x : ℝ) (z : ℕ × ℕ) :
    ‖P₀ (atPoint a x) (atPoint b x) z‖ ≤ tensor c z ∧
    ‖P₁ (atPoint a x) (atPoint b x) z‖ ≤ tensor c z ∧
    ‖P₂ (atPoint a x) (atPoint b x) z‖ ≤ tensor c z :=
  pair_bounds (h.bound x) z

theorem one (x : ℝ) (n : ℕ) :
    (‖(n : ℝ) * a n x‖ ≤ envelope c n ∧ ‖moment (atPoint a x) n‖ ≤ envelope c n) ∧
    (‖(n : ℝ) * b n x‖ ≤ envelope c n ∧ ‖moment (atPoint b x) n‖ ≤ envelope c n) :=
  ⟨one_bounds (a := atPoint a x)
    (fun i => (le_add_of_nonneg_right (abs_nonneg _)).trans (h.bound x i)) n,
   one_bounds (a := atPoint b x)
    (fun i => (le_add_of_nonneg_left (abs_nonneg _)).trans (h.bound x i)) n⟩

private theorem first_entry (z : ℕ × ℕ) (x : ℝ) :
    HasDerivAt (fun y => P₀ (atPoint a y) (atPoint b y) z)
      (P₁ (atPoint a x) (atPoint b x) z) x := by
  rcases z with ⟨n,k⟩
  have hder := (((h.re n x).fun_mul (h.re k x)).fun_add
    ((h.im n x).fun_mul (h.im k x))).const_mul (2 * ((min n k : ℕ) : ℝ) ^ 2)
  simp only [P₀, P₁, valEntry, dxEntry, atPoint]
  convert hder using 1
  ring

private theorem second_entry (z : ℕ × ℕ) (x : ℝ) :
    HasDerivAt (fun y => P₁ (atPoint a y) (atPoint b y) z)
      (P₂ (atPoint a x) (atPoint b x) z) x := by
  rcases z with ⟨n,k⟩
  have hder := (((h.im n x).fun_mul (h.re k x)).fun_sub
    ((h.re n x).fun_mul (h.im k x))).const_mul
      (-2 * ((min n k : ℕ) : ℝ) ^ 2 * ((n : ℝ) - k))
  simp only [P₂, P₀, P₁, valEntry, dxEntry, atPoint]
  convert hder using 1
  ring

theorem first (x : ℝ) :
    HasDerivAt (pressure a b) (∑' z, P₁ (atPoint a x) (atPoint b x) z) x :=
  hasDerivAt_tsum (g := fun z y => P₀ (atPoint a y) (atPoint b y) z)
    (g' := fun z y => P₁ (atPoint a y) (atPoint b y) z) (y₀ := 0)
    h.majorant h.first_entry (fun z y => (h.pair y z).2.1)
    (.of_norm_bounded h.majorant (fun z => (h.pair 0 z).1)) x

theorem second (x : ℝ) :
    HasDerivAt (deriv (pressure a b)) (∑' z, P₂ (atPoint a x) (atPoint b x) z) x := by
  rw [show deriv (pressure a b) = fun y => ∑' z, P₁ (atPoint a y) (atPoint b y) z
    from funext fun y => (h.first y).deriv]
  exact hasDerivAt_tsum (g := fun z y => P₁ (atPoint a y) (atPoint b y) z)
    (g' := fun z y => P₂ (atPoint a y) (atPoint b y) z) (y₀ := 0)
    h.majorant h.second_entry (fun z y => (h.pair y z).2.2)
    (.of_norm_bounded h.majorant (fun z => (h.pair 0 z).2.1)) x

theorem dq (x : ℝ) :
    HasDerivAt (strainField b) (-2 * ∑' n, moment (atPoint a x) n) x := by
  refine (hasDerivAt_tsum (g := fun (n : ℕ) y => (n : ℝ) * b n y)
    (g' := fun n y => moment (atPoint a y) n) (y₀ := 0) h.weight ?_
    (fun n y => (h.one y n).1.2)
    (.of_norm_bounded h.weight (fun n => (h.one 0 n).2.1)) x).const_mul (-2)
  intro n y
  simpa only [moment, atPoint, sq, mul_assoc] using (h.im n y).const_mul (n : ℝ)

theorem dw (m x : ℝ) :
    HasDerivAt (vorticity m a) (2 * ∑' n, moment (atPoint b x) n) x := by
  have h' := hasDerivAt_tsum (g := fun (n : ℕ) y => (n : ℝ) * a n y)
    (g' := fun n y => -moment (atPoint b y) n) (y₀ := 0) h.weight
    (by
      intro n y
      simpa only [moment, atPoint, sq, mul_assoc, neg_mul, mul_neg] using
        (h.re n y).const_mul (n : ℝ))
    (fun n y => by rw [norm_neg]; exact (h.one y n).2.2)
    (.of_norm_bounded h.weight (fun n => (h.one 0 n).1.1)) x
  simpa only [tsum_neg, mul_neg, neg_neg, vorticity] using! (h'.const_mul 2).const_sub m

theorem curvature (m x : ℝ) :
    let P := pressure a b
    let L := deriv (deriv P) x + (deriv (strainField b) x ^ 2 + deriv (vorticity m a) x ^ 2) / 2
    0 ≤ P x ∧ strainField b x ^ 2 / 3 ≤ L ∧ deriv P x ^ 2 ≤ 2 / 3 * P x * L := by
  have hlim := limit_curvature (atPoint a x) (atPoint b x)
    (.of_norm_bounded h.majorant (fun z => (h.pair x z).1))
    (.of_norm_bounded h.majorant (fun z => (h.pair x z).2.1))
    (.of_norm_bounded h.majorant (fun z => (h.pair x z).2.2))
    (.of_norm_bounded h.weight (fun n => (h.one x n).1.2))
    (.of_norm_bounded h.weight (fun n => (h.one x n).2.2))
    (.of_norm_bounded h.weight (fun n => (h.one x n).2.1))
  dsimp only
  rw [(h.second x).deriv, (h.first x).deriv, (h.dq x).deriv, (h.dw m x).deriv,
    show ∀ A B : ℝ, ((-2 * A) ^ 2 + (2 * B) ^ 2) / 2 = 2 * (A ^ 2 + B ^ 2)
      from fun _ _ => by ring]
  exact hlim

end Rotation
end DeGregorio.Pressure

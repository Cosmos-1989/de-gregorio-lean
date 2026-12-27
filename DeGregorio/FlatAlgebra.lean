module
public import DeGregorio.Interval

/-!
# The constants in the interior strain estimate

Two completions of squares are used. The pressure cross term consumes
at most one copy of Λ. Later the error in replacing a by the corrected
gradient is paid for by the accumulated energy.
-/

@[expose] public section
namespace DeGregorio.Flat

theorem cross_term {P L d : ℝ} (hp : 0 ≤ P) (hl : 0 ≤ L) (hd : d ^ 2 ≤ 2 / 3 * P * L)
    (a q : ℝ) : 2 * (6 / 5) * a * d * q ≤ L * q ^ 2 + 6 / 5 * P * a ^ 2 := by
  have h₁ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 4 * (6 / 5 : ℝ) ^ 2 * a ^ 2 * q ^ 2
    by positivity)
  have h₂ : 0 ≤ P * L * a ^ 2 * q ^ 2 := by positivity
  have hs : (2 * (6 / 5) * a * d * q) ^ 2 ≤ (L * q ^ 2 + 6 / 5 * P * a ^ 2) ^ 2 := by
    linarith only [h₁, h₂, sq_nonneg (L * q ^ 2 - 6 / 5 * P * a ^ 2)]
  exact le_of_sq_le_sq hs (by positivity)

/-- The derivative of J(a²+b²)/q in terms of time derivatives of the fields. -/
noncomputable def energyRate (j q a b w m P d : ℝ) :=
  ((q * j * (a ^ 2 + b ^ 2) + j * (2 * a * (-d - w * b) + 2 * b * (w * a))) * q -
    j * (a ^ 2 + b ^ 2) * ((q ^ 2 - w ^ 2 + m ^ 2) / 2 - P)) / q ^ 2

theorem gradient_dissipation {j q m P L d : ℝ} (hj : 0 ≤ j) (hq : 0 < q)
    (hm : 12 * m ^ 2 ≤ q ^ 2) (hp : 0 ≤ P) (hl : 0 ≤ L) (hd : d ^ 2 ≤ 2 / 3 * P * L)
    (a b w : ℝ) :
    j * ((a ^ 2 + b ^ 2) / 2 - L) - 6 / 5 * energyRate j q a b w m P d +
      (1 / 20) * (j * (a ^ 2 + b ^ 2)) ≤ 0 := by
  have he := mul_le_mul_of_nonneg_left (cross_term hp hl hd a q) hj
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ j * (a ^ 2 + b ^ 2) by positivity)
  have hb : 0 ≤ j * P * b ^ 2 := by positivity
  have hw : 0 ≤ j * (a ^ 2 + b ^ 2) * w ^ 2 := by positivity
  unfold energyRate
  field_simp
  linarith only [he, hm', hb, hw]

theorem correction_square {j e v z d b a : ℝ} (hj : 0 ≤ j) (he : 0 ≤ e)
    (hs : j * v ≤ 1 / 500)
    (h : (b - d) ^ 2 + z ^ 2 ≤ 2 * v * e) :
    -(3 * j * d ^ 2) ≤ e / 20 +
      j * ((5 / 4 - 6 / 5) * a ^ 2 - 6 / 5 * b ^ 2 + 5 / 4 * z * a) := by
  have h₁ := mul_le_mul_of_nonneg_right hs he
  have h₂ := mul_le_mul_of_nonneg_left h hj
  have h₃ : 0 ≤ j * (a + 25 / 2 * z) ^ 2 := by positivity
  have h₄ : 0 ≤ j * (b - 2 * d) ^ 2 := by positivity
  have h₅ : 0 ≤ j * (b - d) ^ 2 := by positivity
  have h₆ : 0 ≤ j * d ^ 2 := by positivity
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,he]

end DeGregorio.Flat

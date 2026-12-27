module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.PSeries

/-!
# The half-integer resolvent sum

Take imaginary parts in the partial fraction expansion of the
cotangent on the vertical line with real part one half. The two
tails differ by a single initial term, which exactly cancels the
isolated reciprocal in the expansion.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace DeGregorio.Spectral

def rate (n : ℕ) : ℝ := (n:ℝ) + 1/2
def resolvent (z : ℝ) (n : ℕ) := z / (rate n ^ 2 + z^2)

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem summable_resolvent (z : ℝ) : Summable (resolvent z) := by
  have hi := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  have hj := ((summable_nat_add_iff 1).mpr hi).mul_left (4*|z|)
  refine Summable.of_norm_bounded hj (fun n => ?_)
  have hp := rate_pos n
  simp only [norm_eq_abs,resolvent,abs_div,abs_of_pos (by positivity : 0 < rate n^2+z^2),
    Nat.cast_add,Nat.cast_one]
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),mul_comm (4:ℝ),
    mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold rate
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

def point (z : ℝ) : ℂ := 1/2 + z * Complex.I

theorem point_regular (z : ℝ) : point z ∈ Complex.integerComplement := by
  rintro ⟨n,hn⟩
  have he := congrArg Complex.re hn
  norm_num [point] at he
  have ha : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hb : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
  omega

theorem point_inv (z : ℝ) : (1 / point z).im = -resolvent z 0 := by
  rw [one_div,Complex.inv_im,Complex.normSq_apply]
  norm_num [point,resolvent,rate,sq]
  ring

theorem shifted_cot (z : ℝ) (n : ℕ) :
    (cotTerm (point z) n).im = -(resolvent z n + resolvent z (n+1)) := by
  unfold cotTerm
  rw [Complex.add_im,one_div,one_div,Complex.inv_im,Complex.inv_im,
    Complex.normSq_apply,Complex.normSq_apply]
  norm_num [point,resolvent,rate]
  ring

theorem point_sin (z : ℝ) :
    Complex.sin (π * point z) = (cosh (π*z) : ℂ) := by
  rw [show (π:ℂ) * point z = ((π*z:ℝ):ℂ) * Complex.I + (π:ℂ)/2 by
    unfold point; push_cast; ring,Complex.sin_add_pi_div_two,Complex.cos_mul_I,
    Complex.ofReal_cosh]

theorem point_cot (z : ℝ) :
    ((π:ℂ) * Complex.cot (π * point z)).im = -π * tanh (π*z) := by
  rw [Complex.cot_eq_cos_div_sin,point_sin,
    show (π:ℂ) * point z = ((π*z:ℝ):ℂ) * Complex.I + (π:ℂ)/2 by
      unfold point; push_cast; ring,Complex.cos_add_pi_div_two,Complex.sin_mul_I,
    ← Complex.ofReal_sinh,Real.tanh_eq_sinh_div_cosh]
  rw [div_eq_mul_inv,← Complex.ofReal_inv]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_im,Complex.I_im,
    zero_mul,add_zero,mul_zero,mul_one,zero_add]
  ring

theorem odd_lattice (z : ℝ) :
    (∑' n : ℕ, resolvent z n) = π/2 * tanh (π*z) := by
  have hc := summable_cotTerm (point_regular z)
  have he : HasSum (fun n => cotTerm (point z) n) (π * Complex.cot (π * point z) - 1 / point z) := by
    rw [cot_series_rep' (point_regular z)]
    exact hc.hasSum
  have hi := (Complex.hasSum_im he).tsum_eq
  have hs := summable_resolvent z
  have ht := (summable_nat_add_iff 1).mpr hs
  simp only [shifted_cot,Complex.sub_im,point_cot,point_inv,tsum_neg,
    hs.tsum_add ht] at hi
  linarith only [hi,hs.tsum_eq_zero_add]

end DeGregorio.Spectral

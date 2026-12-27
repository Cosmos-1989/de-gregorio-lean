module
public import DeGregorio.AdvectionSymbol
public import DeGregorio.SmoothPressure

/-!
# The transport commutator is the odd-weight pressure

The pairwise algebra is performed before summation. Absolute
summability, including on the axes and the diagonal, allows the
quadrant regrouping. The last step uses the original pressure series.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace DeGregorio.Fourier

theorem derivative_hilbert {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g)
    (hh : Hilbert f g) : Hilbert (deriv f) (deriv g) := by
  intro n
  rw [derivative hg, derivative hf, hh n]
  ring

def adv (u w : ℝ → ℝ) (z : ℤ × ℤ) :=
  transformed (times u (deriv w)) z - times u (deriv (deriv u)) z

def carrier (u : ℝ → ℝ) (x : ℝ) (n : ℤ) := coeff u n * basis n x

theorem carrier_neg (u : ℝ → ℝ) (x : ℝ) (n : ℤ) :
    carrier u x (-n) = conj (carrier u x n) := by
  rw [carrier, conj_coeff, basis_neg, carrier, map_mul]

variable {u w : ℝ → ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
  (hh : Hilbert w (deriv u))
include hu hw

theorem adv_summable : Summable (adv u w) :=
  (transformed_summable (product hu hw.derivative).summable).sub
    (product hu hu.derivative.derivative).summable

include hh

theorem adv_term (x : ℝ) (n j : ℤ) :
    wave (adv u w) x (n,j) = advSymbol n j * (carrier u x n * carrier u x j) := by
  simp only [wave, adv, transformed, times, total, basis_add, carrier, advSymbol]
  rw [derivative_hilbert hw hu.derivative hh j, gradient_coeff hu hw hh j]
  ring

def bothOrders (u w : ℝ → ℝ) (x : ℝ) (z : ℤ × ℤ) :=
  wave (adv u w) x z + wave (adv u w) x z.swap

theorem both_terms (x : ℝ) (n j : ℤ) :
    bothOrders u w x (n,j) =
      (advSymbol n j + advSymbol j n) * (carrier u x n * carrier u x j) := by
  simp only [bothOrders, Prod.swap_prod_mk, adv_term hu hw hh]
  ring

omit hu hw hh in
private theorem conj_sum (a b : ℂ) :
    a * conj b + conj a * b = 2 * ((a.re * b.re + a.im * b.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

theorem both_quadrants (x : ℝ) (n j : ℕ) :
    (bothOrders u w x (n,j) + bothOrders u w x (n,-j)) +
    (bothOrders u w x (-n,j) + bothOrders u w x (-n,-j)) =
    2 * (Pressure.P₀ (Pressure.atPoint (Pressure.realPart u) x)
      (Pressure.atPoint (Pressure.imagPart u) x) (n,j) : ℂ) := by
  have hm : advSymbol (-n) j + advSymbol j (-n) = 2 * (↑(min n j) : ℂ) ^ 2 := by
    rw [← adv_neg (-n) j, ← adv_neg j (-n), neg_neg, adv_opposite]
  simp only [both_terms hu hw hh, adv_neg (n : ℤ) j, adv_neg (j : ℤ) n, adv_same,
    adv_opposite, hm, carrier_neg, add_zero, zero_mul, zero_add]
  rw [← mul_add, conj_sum]
  simp only [carrier, Pressure.re_basis, Pressure.im_basis, Pressure.P₀, Pressure.atPoint,
    Pressure.valEntry]
  push_cast
  rw [← Nat.cast_min, Complex.ofReal_natCast]
  ring

theorem advection_sum (x : ℝ) :
    HasSum (wave (adv u w) x) (Pressure.P u x : ℂ) := by
  have hs := wave_summable (adv_summable hu hw) x
  have ho : HasSum (bothOrders u w x) ((∑' z, wave (adv u w) x z) +
      ∑' z, wave (adv u w) x z) := symmetrize hs.hasSum
  have hl (k : ℤ) : bothOrders u w x (0,k) = 0 := by
    rw [both_terms hu hw hh, (adv_zero k).1, (adv_zero k).2, add_zero, zero_mul]
  have hr (k : ℤ) : bothOrders u w x (k,0) = 0 := by
    rw [both_terms hu hw hh, (adv_zero k).1, (adv_zero k).2, add_zero, zero_mul]
  have hr₀ := Pressure.phases hu
  have hv : Summable (Pressure.P₀ (Pressure.atPoint (Pressure.realPart u) x)
      (Pressure.atPoint (Pressure.imagPart u) x)) :=
    .of_norm_bounded hr₀.majorant (fun z => (hr₀.pair x z).1)
  have he := ho.tsum_eq.symm.trans (quadrants ho.summable hl hr)
  simp_rw [both_quadrants hu hw hh x, tsum_mul_left, ← Complex.ofReal_tsum] at he
  apply hs.hasSum_iff.mpr
  rw [Pressure.P, hr₀.tails, Pressure.pressure, hv.tsum_prod]
  linear_combination he / 2

end DeGregorio.Fourier

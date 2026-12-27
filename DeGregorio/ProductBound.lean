module
public import DeGregorio.JetProduct

/-! # Bounding products by lower energies and one top derivative -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

variable {f g q w : ℝ → ℝ} {B : ℝ} {k : ℕ} {A : Expression}

theorem mass_of_sum (hf : Continuous f) (hg : Continuous g) {r : ℝ → ℝ}
    (hr : Continuous r) (h : ∀ x, r x^2 ≤ 2*(f x^2+g x^2)) :
    mass r ≤ 2*(mass f + mass g) := by
  have sq {a : ℝ → ℝ} (ha : Continuous a) :
      IntervalIntegrable (fun x => a x^2) volume 0 (2*π) :=
    (ha.pow 2).intervalIntegrable _ _
  unfold mass
  rw [← intervalIntegral.integral_add (sq hf) (sq hg),← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on two_pi_pos.le (sq hr)
    (((sq hf).add (sq hg)).const_mul _) (fun x _ => h x)

theorem mass_product (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x^2 ≤ B) : mass (fun x => f x*g x) ≤ B*mass g := by
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on two_pi_pos.le
    (((hf.mul hg).pow 2).intervalIntegrable _ _)
    ((continuous_const.mul (hg.pow 2)).intervalIntegrable _ _) ?_
  intro x _
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (h _) (sq_nonneg _)

theorem jet_hilbert (hq : SmoothDatum q) (hw : SmoothDatum w)
    (hh : Hilbert w q) (j : ℕ) : Hilbert (iteratedDeriv j w) (iteratedDeriv j q) := by
  intro n
  rw [Fourier.jet hq,Fourier.jet hw,hh n]
  ring

def Lower (w : ℝ → ℝ) (k : ℕ) (B : ℝ) := ∀ j < k, mass (iteratedDeriv j w) ≤ B

theorem Lower.sup {i : ℕ} (h : Lower w k B) (hw : SmoothDatum w) (hi : i+1 < k)
    (x : ℝ) : iteratedDeriv i w x ^ 2 ≤ 32*B := by
  have e := embed (hw.jet i) x
  rw [← iteratedDeriv_succ] at e
  linarith only [e,h i (by omega),h (i+1) hi]

theorem Lower.transfer (h : Lower w k B) (hq : SmoothDatum q) (hw : SmoothDatum w)
    (hh : Hilbert w q) : Lower q k B :=
  fun j hj => (hilbert (hw.jet j).1.continuous (hq.jet j).1.continuous
    (jet_hilbert hq hw hh j)).trans (h j hj)

theorem Lower.mass_le (h : Lower w k B) (hb : 1 ≤ B) {i : ℕ} (hi : i ≤ k) :
    mass (iteratedDeriv i w) ≤ B*(1+mass (iteratedDeriv k w)) := by
  rcases hi.eq_or_lt with rfl|hl
  · nlinarith only [hb,nonneg (iteratedDeriv i w)]
  · nlinarith only [h i hl,hb,nonneg (iteratedDeriv k w)]

theorem term_bound {i j : ℕ} (hk : 4 ≤ i+j) (hb : 1 ≤ B)
    (h : Lower w (i+j) B) (hq : SmoothDatum q) (hw : SmoothDatum w) (hh : Hilbert w q) :
    mass (fun x => iteratedDeriv i q x * iteratedDeriv j w x) ≤
      32*B^2*(1+mass (iteratedDeriv (i+j) w)) := by
  have hv := h.transfer hq hw hh
  have hi := (hq.jet i).1.continuous
  have hj := (hw.jet j).1.continuous
  have hn : 0 ≤ 32*B := by linarith
  rw [show 32*B^2*(1+mass (iteratedDeriv (i+j) w)) =
    32*B*(B*(1+mass (iteratedDeriv (i+j) w))) by ring]
  by_cases hy : i+1 < i+j
  · exact (mass_product hi hj (hv.sup hq hy)).trans
      (mul_le_mul_of_nonneg_left (h.mass_le hb (by omega)) hn)
  · have e := (hilbert (hw.jet i).1.continuous hi
      (jet_hilbert hq hw hh i)).trans (h.mass_le hb (by omega))
    simp_rw [mul_comm (iteratedDeriv i q _) (iteratedDeriv j w _)]
    exact (mass_product hj hi (h.sup hw (show j+1 < i+j by omega))).trans
      (mul_le_mul_of_nonneg_left e hn)

end DeGregorio.Galerkin

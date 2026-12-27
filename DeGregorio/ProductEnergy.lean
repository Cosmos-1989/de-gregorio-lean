module
public import DeGregorio.ProductBound

/-! # Higher energy inequalities from the differentiated equation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

private theorem add_le (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith only [sq_nonneg (x-y)]

private theorem sub_le (x y : ℝ) : (x-y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith only [sq_nonneg (x+y)]

variable {A : Expression} {k : ℕ} {B : ℝ}

theorem Product.bound (p : Product k A) (hk : 4 ≤ k) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q w, SmoothDatum q → SmoothDatum w → Hilbert w q → Lower w k B →
      mass (A q w) ≤ C*(1+mass (iteratedDeriv k w)) := by
  induction p with
  | term i j =>
    exact ⟨32*B^2,by positivity,fun _ _ hq hw hh h => term_bound hk hb h hq hw hh⟩
  | add a b ia ib =>
    obtain ⟨C,hC,ec⟩ := ia hk
    obtain ⟨D,hD,ed⟩ := ib hk
    refine ⟨2*(C+D),by positivity,?_⟩
    intro q w hq hw hh h
    have ca := (a.smooth hq hw).1.continuous
    have cb := (b.smooth hq hw).1.continuous
    refine (mass_of_sum ca cb (ca.add cb) (fun x => ?_)).trans ?_
    · exact add_le _ _
    · linarith only [ec q w hq hw hh h,ed q w hq hw hh h]
  | sub a b ia ib =>
    obtain ⟨C,hC,ec⟩ := ia hk
    obtain ⟨D,hD,ed⟩ := ib hk
    refine ⟨2*(C+D),by positivity,?_⟩
    intro q w hq hw hh h
    have ca := (a.smooth hq hw).1.continuous
    have cb := (b.smooth hq hw).1.continuous
    refine (mass_of_sum ca cb (ca.sub cb) (fun x => ?_)).trans ?_
    · exact sub_le _ _
    · linarith only [ec q w hq hw hh h,ed q w hq hw hh h]

theorem forced {u d c r : ℝ → ℝ} (hu : SmoothDatum u) (hd : SmoothDatum d)
    (hc : Continuous c) (hr : Continuous r)
    (he : ∀ x, c x + u x * deriv d x = r x) (hq : ∀ x, |deriv u x| ≤ B) :
    |rate d c| ≤ (1+B)*mass d + mass r := by
  have i {f : ℝ → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun x => f x^2) volume 0 (2*π) :=
    (hf.pow 2).intervalIntegrable _ _
  unfold mass
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((i hd.1.continuous).const_mul _) (i hr)]
  refine transport hu hd hc ((continuous_const.mul (hd.1.continuous.pow 2)).add (hr.pow 2)) ?_
  intro x _
  rw [he]
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp (hq x)).1 (sq_nonneg (d x))
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp (hq x)).2 (sq_nonneg (d x))
  rw [abs_le]
  constructor <;> nlinarith only [ha,hb,sq_nonneg (d x - r x),sq_nonneg (d x + r x)]

theorem higher_rate (hk : 4 ≤ k) (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u w, SmoothDatum u → SmoothDatum w →
      Hilbert w (deriv u) → Lower w k B →
      |rate (iteratedDeriv k w) (iteratedDeriv k (rhs u w))| ≤
        C*(1+mass (iteratedDeriv k w)) := by
  obtain ⟨A,p,hA⟩ := differentiated k
  obtain ⟨C,hC,bd⟩ := p.bound hk hb
  refine ⟨1+32*B+C,by positivity,?_⟩
  intro u w hu hw hh h
  have q := h.transfer hu.derivative hw hh
  have hq (x : ℝ) : |deriv u x| ≤ 32*B := by
    have e := q.sup hu.derivative (show 0+1 < k by omega) x
    rw [iteratedDeriv_zero] at e
    nlinarith only [e,hb,sq_abs (deriv u x),sq_nonneg (|deriv u x|-1)]
  exact (forced hu (hw.jet k) ((rhs_smooth hu hw).jet k).1.continuous
    (p.smooth hu.derivative hw).1.continuous (hA u w hu hw) hq).trans
      (by linarith only [bd _ _ hu.derivative hw hh h,hb])

end DeGregorio.Galerkin

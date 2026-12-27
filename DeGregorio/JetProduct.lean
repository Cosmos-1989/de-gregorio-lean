module
public import DeGregorio.CommonTime

/-! # A homogeneous expression for differentiated transport -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

abbrev Expression := (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ

/-- An expression homogeneous in the total number of spatial derivatives.
The inputs are strain and vorticity. -/
inductive Product : ℕ → Expression → Prop
  | term (i j : ℕ) : Product (i+j) (fun q w x => iteratedDeriv i q x * iteratedDeriv j w x)
  | add {k A B} (a : Product k A) (b : Product k B) : Product k (fun q w x => A q w x+B q w x)
  | sub {k A B} (a : Product k A) (b : Product k B) : Product k (fun q w x => A q w x-B q w x)

variable {q w u : ℝ → ℝ} {k : ℕ} {A : Expression}

theorem Product.smooth (h : Product k A) (hq : SmoothDatum q) (hw : SmoothDatum w) :
    SmoothDatum (A q w) := by
  induction h with
  | term i j =>
    exact ⟨(hq.jet i).1.mul (hw.jet j).1,(hq.jet i).2.mul (hw.jet j).2⟩
  | add _ _ ha hb => exact ⟨ha.1.add hb.1,ha.2.add hb.2⟩
  | sub _ _ ha hb => exact ha.sub hb

theorem Product.diff (h : Product k A) :
    ∃ B, Product (k+1) B ∧ ∀ q w, SmoothDatum q → SmoothDatum w → deriv (A q w) = B q w := by
  induction h with
  | term i j =>
    have he : Product (i+j+1)
        (fun q w x => iteratedDeriv (i+1) q x * iteratedDeriv j w x) := by
      rw [show i+j+1 = (i+1)+j by omega]
      exact term _ _
    refine ⟨_,he.add (term i (j+1)),?_⟩
    intro q w hq hw
    funext x
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact ((((contDiff_infty_iff_deriv.mp (hq.jet i).1).1 x).hasDerivAt).fun_mul
      (((contDiff_infty_iff_deriv.mp (hw.jet j).1).1 x).hasDerivAt)).deriv
  | add ha hb ia ib =>
    obtain ⟨_,a,ea⟩ := ia
    obtain ⟨_,b,eb⟩ := ib
    refine ⟨_,a.add b,?_⟩
    intro q w hq hw
    rw [← ea q w hq hw,← eb q w hq hw]
    funext x
    exact ((((contDiff_infty_iff_deriv.mp (ha.smooth hq hw).1).1 x).hasDerivAt).fun_add
      (((contDiff_infty_iff_deriv.mp (hb.smooth hq hw).1).1 x).hasDerivAt)).deriv
  | sub ha hb ia ib =>
    obtain ⟨_,a,ea⟩ := ia
    obtain ⟨_,b,eb⟩ := ib
    refine ⟨_,a.sub b,?_⟩
    intro q w hq hw
    rw [← ea q w hq hw,← eb q w hq hw]
    funext x
    exact ((((contDiff_infty_iff_deriv.mp (ha.smooth hq hw).1).1 x).hasDerivAt).fun_sub
      (((contDiff_infty_iff_deriv.mp (hb.smooth hq hw).1).1 x).hasDerivAt)).deriv

theorem differentiated (k : ℕ) : ∃ A, Product k A ∧
    ∀ u w, SmoothDatum u → SmoothDatum w → ∀ x,
      iteratedDeriv k (rhs u w) x + u x*deriv (iteratedDeriv k w) x = A (deriv u) w x := by
  induction k with
  | zero =>
    refine ⟨_,Product.term 0 0,?_⟩
    intro u w _ _ x
    simp [rhs]
  | succ k ih =>
    obtain ⟨A,a,h⟩ := ih
    obtain ⟨B,b,d⟩ := a.diff
    have ht : Product (k+1) (fun q w x => q x * iteratedDeriv (k+1) w x) := by
      simpa only [zero_add,iteratedDeriv_zero] using Product.term 0 (k+1)
    refine ⟨_,b.sub ht,?_⟩
    intro u w hu hw x
    have e : (fun y => iteratedDeriv k (rhs u w) y + u y*deriv (iteratedDeriv k w) y) =
        A (deriv u) w := funext (h u w hu hw)
    have hd {f : ℝ → ℝ} (hf : SmoothDatum f) :=
      ((contDiff_infty_iff_deriv.mp hf.1).1 x).hasDerivAt
    have he := ((hd ((rhs_smooth hu hw).jet k)).fun_add
      ((hd hu).fun_mul (hd (hw.jet k).derivative))).deriv
    rw [e, d _ _ hu.derivative hw] at he
    simp only [iteratedDeriv_succ]
    linarith only [he]

end DeGregorio.Galerkin

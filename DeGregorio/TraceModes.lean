module
public import DeGregorio.TraceWave
public import DeGregorio.SmoothPressure

/-!
# The analytic combination of strain and vorticity

Only the positive-frequency coefficients of the velocity enter.
The zero coefficient of the vorticity is retained in the identity.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Trace
open Pressure

def coeffAt (u : ℝ → ℝ) (x : ℝ) (n : ℕ) := coeff u n * Fourier.basis n x
def tail (u : ℝ → ℝ) (x : ℝ) (k : ℕ) :=
  ∑' n, if k < n then coeffAt u x n else 0
def jet (u w : ℝ → ℝ) (x : ℝ) : ℂ :=
  ((deriv u x : ℝ) : ℂ) + (((coeff w 0).re-w x:ℝ):ℂ)*Complex.I

theorem mode_norm (u : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ‖coeffAt u x n‖ = ‖coeff u n‖ := by
  rw [coeffAt,norm_mul,Fourier.basis_norm,mul_one]

theorem mode_shift (u : ℝ → ℝ) (x y : ℝ) (n : ℕ) :
    coeffAt u (x+y) n = coeffAt u x n * Fourier.basis n y := by
  rw [coeffAt,coeffAt,Fourier.basis_shift,mul_assoc]

variable {u w : ℝ → ℝ}

theorem weighted (hu : SmoothDatum u) :
    Summable (fun n : ℕ => (n:ℝ) * ‖coeff u n‖) := by
  refine .of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (Fourier.weighted hu)
  exact mul_le_mul (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (Complex.norm_le_abs_re_add_abs_im _) (by positivity) (by positivity)

theorem mode_sum (hu : SmoothDatum u) (x : ℝ) :
    Summable (fun n : ℕ => (n:ℂ) * coeffAt u x n) :=
  .of_norm_bounded (weighted hu) (fun n => by rw [norm_mul,Complex.norm_natCast,mode_norm])

theorem jet_series (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hh : Hilbert w (deriv u)) (x : ℝ) :
    jet u w x = (2*Complex.I) * ∑' n : ℕ, (n:ℂ) * coeffAt u x n := by
  have ha : deriv u x = -2 * ∑' n : ℕ, (n:ℝ)*imagPart u n x :=
    (congrFun (strain_eq hu) x).symm
  have hb : w x = (coeff w 0).re - 2 * ∑' n : ℕ, (n:ℝ)*realPart u n x :=
    (congrFun (vorticity_eq hu hw hh) x).symm
  have hr (n : ℕ) : (coeffAt u x n).re = realPart u n x := re_basis _ _ _
  have hi (n : ℕ) : (coeffAt u x n).im = imagPart u n x := im_basis _ _ _
  apply Complex.ext <;>
    simp [jet,Complex.re_tsum (mode_sum hu x),Complex.im_tsum (mode_sum hu x),
      Complex.mul_re,Complex.mul_im,hr,hi,ha,hb]

theorem cut_sum (hu : SmoothDatum u) (x : ℝ) (k : ℕ) :
    Summable (fun n : ℕ => if k < n then coeffAt u x n else 0) := by
  refine .of_norm_bounded ((Fourier.summable hu).norm.comp_injective Int.ofNat_injective)
    (fun n => ?_)
  split
  · exact (mode_norm _ _ _).le
  · rw [norm_zero]; exact norm_nonneg _

theorem tail_sq (hu : SmoothDatum u) (x : ℝ) (k : ℕ) :
    2*(2*(k:ℝ)+1) * ‖tail u x k‖^2 =
      oddTerm (atPoint (realPart u) x) (atPoint (imagPart u) x) k := by
  rw [Complex.sq_norm,Complex.normSq_apply,tail,Complex.re_tsum (cut_sum hu x k),
    Complex.im_tsum (cut_sum hu x k)]
  simp only [oddTerm,cut,atPoint,apply_ite Complex.re,apply_ite Complex.im,
    coeffAt,re_basis,im_basis,Complex.zero_re,Complex.zero_im,sq]

theorem pressure_sum (hu : SmoothDatum u) (x : ℝ) :
    HasSum (fun k : ℕ => 2*(2*(k:ℝ)+1) * ‖tail u x k‖^2) (P u x) := by
  have h := phases hu
  have hi := (odd_formula (h.unweighted x).1 (h.unweighted x).2
    (.of_norm_bounded h.majorant (fun z => (h.pair x z).1))).1
  simpa only [tail_sq hu,P,oddPressure] using hi.hasSum

end DeGregorio.Trace

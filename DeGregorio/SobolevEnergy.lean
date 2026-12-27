module
public import DeGregorio.ThirdRate
public import DeGregorio.EndpointNorm

/-! # The endpoint norm, the Eulerian pairing and logarithmic growth -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Sobolev
open Energy Fourier

/-- The square of the endpoint norm uses only orders zero and three. -/
def square (f : ℝ → ℝ) := mass f + mass (third f)

def pairing (f g : ℝ → ℝ) := rate f g + rate (third f) (third g)

theorem square_nonneg (f : ℝ → ℝ) : 0 ≤ square f := add_nonneg (nonneg _) (nonneg _)

theorem norm_sq (f : ℝ → ℝ) : Fisher.norm3 f ^ 2 = square f := sq_sqrt (square_nonneg f)

theorem pairing_bound {u w : ℝ → ℝ} {M : ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
    (hh : Hilbert w (deriv u))
    (hv : ∀ r ∈ Icc 0 (2*π), |w r| ≤ M) (hq : ∀ r ∈ Icc 0 (2*π), |deriv u r| ≤ M) :
    |pairing w (rhs u w)| ≤ 62*M*square w := by
  have h : 0 ≤ M := (abs_nonneg _).trans (hv 0 (left_mem_Icc.mpr two_pi_pos.le))
  have l : Tendsto (fun m : ℝ => 62*m*square w) (𝓝[>] M) (𝓝 (62*M*square w)) :=
    (show Continuous (fun m : ℝ => 62*m*square w) by fun_prop).continuousWithinAt
  apply ge_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with m hm
  have h' : M < m := hm
  have t := top hu hw hh (h.trans_lt h') (fun x hx => (hv x hx).trans h'.le)
    (fun x hx => (hq x hx).trans h'.le)
  have b : |rate w (rhs u w)| ≤ 3*m*mass w := bottom hu hw
    (fun x hx => (hq x hx).trans h'.le)
  refine (abs_add_le _ _).trans ?_
  unfold square
  linarith only [t,b,mul_nonneg (h.trans h'.le) (nonneg w)]

theorem square_deriv {w : Field} (hw : Smooth w) (t : ℝ) :
    HasDerivAt (fun s => square (w s)) (pairing (w t) (dt w t)) t := by
  have h : Smooth (fun s => third (w s)) := hw.space_smooth.space_smooth.space_smooth
  have e := (mass_deriv hw t).add (mass_deriv h t)
  rw [third_time hw t] at e
  exact e

theorem square_cont {w : Field} (hw : Smooth w) : Continuous (fun t => square (w t)) :=
  continuous_iff_continuousAt.mpr fun t => (square_deriv hw t).continuousAt

def height (f : ℝ → ℝ) := log (1+square f)

theorem height_ge (f : ℝ → ℝ) : 0 ≤ height f :=
  log_nonneg (le_add_of_nonneg_right (square_nonneg f))

theorem height_cont {w : Field} (hw : Smooth w) : Continuous (fun t => height (w t)) :=
  (continuous_const.add (square_cont hw)).log fun _ =>
    (add_pos_of_pos_of_nonneg one_pos (square_nonneg _)).ne'

theorem logarithmic {w : Field} (hw : Smooth w) {t M : ℝ} (hm : 0 ≤ M)
    (h : |pairing (w t) (dt w t)| ≤ M*square (w t)) :
    ∃ d, HasDerivAt (fun s => height (w s)) d t ∧ |d| ≤ M := by
  have hp := add_pos_of_pos_of_nonneg one_pos (square_nonneg (w t))
  refine ⟨_, ((square_deriv hw t).const_add 1).log hp.ne',?_⟩
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hm,h]

end DeGregorio.Sobolev

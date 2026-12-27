module
public import DeGregorio.WeightedMass
public import DeGregorio.LogPlane

/-!
# The shorter radius in an unbalanced pair

On r ≤ τ(s+h) we may enlarge the integrand by replacing the last
denominator r+s+h by s+h. The r integral then has a closed form.
The shift h may vanish and both estimates below are uniform in h.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Scale
open Ray

def thin (f g : ℝ → ℝ) (τ h : ℝ) (p : ℝ × ℝ) :=
  g p.2 / p.2 / (p.2+h) * (Ioc 0 (τ*(p.2+h))).indicator (fun r => f r / r) p.1

def slice (f g : ℝ → ℝ) (τ h s : ℝ) :=
  g s / s / (s+h) * ∫ r in (0:ℝ)..τ*(s+h), f r / r

variable {f g : ℝ → ℝ} {R B τ h : ℝ}

theorem thin_meas (hf : Continuous f) (hg : Continuous g) (τ h : ℝ) :
    Measurable (thin f g τ h) := by
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ τ*(p.2+h)} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (by fun_prop))
  unfold thin
  exact Measurable.mul (by fun_prop)
    ((show Measurable (fun p : ℝ × ℝ => f p.1 / p.1) by fun_prop).indicator hm)

variable (hf : Density f R B) (hg : Density g R B) (ht : 0 < τ) (hh : 0 ≤ h)

include hf hg hh in
theorem thin_pos {r s : ℝ} (_hr : 0 < r) (hs : 0 < s) :
    0 ≤ thin f g τ h (r,s) := by
  have hp := hg.pos s hs
  exact mul_nonneg (div_nonneg (div_nonneg hp hs.le) (by dsimp; positivity))
    (indicator_nonneg (s := Ioc 0 (τ*(s+h)))
      (f := fun t => f t/t) (fun t hm => div_nonneg (hf.pos t hm.1) hm.1.le) r)

include hf ht hh in
theorem thin_row (g : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun r => thin f g τ h (r,s)) ray ∧
    (∫ r, thin f g τ h (r,s) ∂ray) = slice f g τ h s := by
  have hu := hf.quotient_int (τ*(s+h))
  have hv := (integrable_indicator_iff measurableSet_Ioc).mpr
    (hu.mono_set Ioc_subset_Icc_self)
  refine ⟨(hv.const_mul (g s/s/(s+h))).integrableOn (s := Ioi 0),?_⟩
  simp only [thin,slice,ray,integral_const_mul,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self,
    intervalIntegral.integral_of_le (show 0 ≤ τ*(s+h) by positivity)]

include hf hg ht hh

theorem slice_first {s : ℝ} (hs : 0 < s) :
    slice f g τ h s ≤ (2*R*τ) * (g s/s) := by
  have hp := hg.pos s hs
  refine (mul_le_mul_of_nonneg_left (hf.quotient_first (by positivity : 0 ≤ τ*(s+h)))
    (by positivity : 0 ≤ g s/s/(s+h))).trans_eq ?_
  field_simp

theorem slice_second {s : ℝ} (hs : 0 < s) :
    slice f g τ h s ≤ (3*B*√τ) * (g s/(s*√s)) := by
  have hp := hg.pos s hs
  have hb := hg.B_nonneg
  refine (mul_le_mul_of_nonneg_left (hf.quotient_second (by positivity : 0 < τ*(s+h)))
    (by positivity : 0 ≤ g s/s/(s+h))).trans ?_
  rw [sqrt_mul ht.le]
  have hu : √(s+h)*√s ≤ s+h := by
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (le_add_of_nonneg_right hh))
      (sqrt_nonneg _)).trans_eq (mul_self_sqrt (by positivity))
  field_simp
  linear_combination (g s*B)*hu

end DeGregorio.Scale

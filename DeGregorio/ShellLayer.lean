module
public import DeGregorio.LogPlane
public import DeGregorio.FarTail

/-! # The inverse cube as a superposition of squares -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

def cut (f : ℝ → ℝ) (t : ℝ) := (Ioo 0 t).indicator f
def mass (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, f s
def layer (f g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :=
  3*(t^4)⁻¹ * (cut f t p.1 * cut g t p.2)
def cost (f g : ℝ → ℝ) (t : ℝ) := 3*(t^4)⁻¹ * (mass f t * mass g t)

variable {f g : ℝ → ℝ} {t : ℝ}

theorem cut_int (hf : Continuous f) (t : ℝ) : Integrable (cut f t) ray :=
  ((integrable_indicator_iff measurableSet_Ioo).mpr
    (hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).integrableOn

theorem cut_mass (f : ℝ → ℝ) (ht : 0 ≤ t) : (∫ r, cut f t r ∂ray) = mass f t := by
  rw [cut,ray,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self,mass,intervalIntegral.integral_of_le ht,
    integral_Ioc_eq_integral_Ioo]

theorem cut_meas {α : Type*} [MeasurableSpace α] {x y : α → ℝ}
    (hf : Continuous f) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a => cut f (x a) (y a)) := by
  have he : (fun a => cut f (x a) (y a)) =
      {a | 0 < y a ∧ y a < x a}.indicator (fun a => f (y a)) := by
    ext a
    simp [cut,indicator]
  rw [he]
  exact (hf.measurable.comp hy).indicator
    ((measurableSet_lt measurable_const hy).inter (measurableSet_lt hy hx))

theorem layer_meas (hf : Continuous f) (hg : Continuous g) :
    Measurable (Function.uncurry (layer f g)) :=
  (measurable_const.mul (measurable_fst.pow_const 4).inv).mul
    ((cut_meas hf measurable_fst measurable_snd.fst).mul
      (cut_meas hg measurable_fst measurable_snd.snd))

theorem layer_int (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    Integrable (layer f g t) quadrant :=
  ((cut_int hf t).mul_prod (cut_int hg t)).const_mul _

theorem layer_mass (f g : ℝ → ℝ) (ht : 0 ≤ t) :
    (∫ p, layer f g t p ∂quadrant) = cost f g t := by
  unfold layer cost
  rw [integral_const_mul,integral_prod_mul (cut f t) (cut g t),cut_mass f ht,cut_mass g ht]

theorem layer_nonneg (hf : ∀ r, 0 < r → 0 ≤ f r) (hg : ∀ r, 0 < r → 0 ≤ g r)
    (t : ℝ) (p : ℝ × ℝ) : 0 ≤ layer f g t p :=
  mul_nonneg (by positivity) (mul_nonneg (indicator_nonneg (fun r (hr : r ∈ Ioo 0 t) => hf r hr.1) _)
    (indicator_nonneg (fun r (hr : r ∈ Ioo 0 t) => hg r hr.1) _))

end DeGregorio.Shell

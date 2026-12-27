module
public import DeGregorio.ShellLayer
public import DeGregorio.RayDensities

/-! # A continuous estimate for the same-sign interaction -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

def major (f g : ℝ → ℝ) (p : ℝ × ℝ) := f p.1 * g p.2 / (max p.1 p.2)^3
def pair (f g : ℝ → ℝ) (p : ℝ × ℝ) := f p.1 * g p.2 / (p.1+p.2)^3

theorem layer_eval (f g : ℝ → ℝ) (p : ℝ × ℝ) (hr : 0 < p.1) (hs : 0 < p.2) :
    (∫ t, layer f g t p ∂ray) = major f g p := by
  have hm : 0 < max p.1 p.2 := lt_max_of_lt_left hr
  have he : (fun t => layer f g t p) =
      (Ioi (max p.1 p.2)).indicator (fun t => (3*(f p.1 * g p.2))*(t^4)⁻¹) := by
    ext t
    by_cases h : max p.1 p.2 < t
    · have hu := max_lt_iff.mp h
      rw [layer,cut,cut,indicator_of_mem (show p.1 ∈ Ioo 0 t from ⟨hr,hu.1⟩),
        indicator_of_mem (show p.2 ∈ Ioo 0 t from ⟨hs,hu.2⟩),indicator_of_mem (mem_Ioi.mpr h)]
      ring
    rw [indicator_of_notMem (show t ∉ Ioi (max p.1 p.2) from h),layer,cut,cut]
    rw [max_lt_iff] at h
    by_cases hx : p.1 < t
    · rw [indicator_of_notMem (show p.2 ∉ Ioo 0 t from fun ht => h ⟨hx,ht.2⟩),mul_zero,mul_zero]
    rw [indicator_of_notMem (show p.1 ∉ Ioo 0 t from fun ht => hx ht.2),zero_mul,mul_zero]
  have hi := Flux.fourth_eval (inv_pos.mpr hm)
  rw [inv_inv] at hi
  rw [he,ray,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hm.le),integral_const_mul,hi,major,inv_pow]
  ring

variable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
  (hn : ∀ r, 0 < r → 0 ≤ f r) (hp : ∀ r, 0 < r → 0 ≤ g r)
include hf hg hn hp

theorem product (hi : Integrable (cost f g) ray) :
    Integrable (Function.uncurry (layer f g)) (ray.prod quadrant) := by
  refine (integrable_prod_iff (layer_meas hf hg).aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (layer_int hf hg),hi.congr ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [← layer_mass f g (mem_Ioi.mp ht).le]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    change layer f g t p = ‖layer f g t p‖
    rw [norm_eq_abs,abs_of_nonneg (layer_nonneg hn hp t p)])

theorem cubic (hi : Integrable (cost f g) ray) :
    Integrable (pair f g) quadrant ∧
      (∫ p, pair f g p ∂quadrant) ≤ ∫ t, cost f g t ∂ray := by
  have ht := product hf hg hn hp hi
  have h₁ : (fun p => ∫ t, layer f g t p ∂ray) =ᵐ[quadrant] major f g := by
    filter_upwards [quadrant_regular] with p hh
    exact layer_eval f g p hh.1 hh.2.1
  have h₂ : (fun t => ∫ p, layer f g t p ∂quadrant) =ᵐ[ray] cost f g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact layer_mass f g (mem_Ioi.mp ht').le
  have hj : Integrable (major f g) quadrant := ht.integral_prod_right.congr h₁
  have hm : Measurable (pair f g) := ((hf.measurable.comp measurable_fst).mul
    (hg.measurable.comp measurable_snd)).div ((measurable_fst.add measurable_snd).pow_const 3)
  have hle : ∀ᵐ p ∂quadrant, 0 ≤ pair f g p ∧ pair f g p ≤ major f g p := by
    filter_upwards [quadrant_regular] with p hh
    have hu := mul_nonneg (hn _ hh.1) (hp _ hh.2.1)
    have he : 0 < max p.1 p.2 := lt_max_of_lt_left hh.1
    refine ⟨div_nonneg hu (pow_nonneg (add_pos hh.1 hh.2.1).le _),
      div_le_div_of_nonneg_left hu (pow_pos he _) (pow_le_pow_left₀ he.le ?_ _)⟩
    exact max_le (le_add_of_nonneg_right hh.2.1.le) (le_add_of_nonneg_left hh.1.le)
  have hk : Integrable (pair f g) quadrant := hj.mono' hm.aestronglyMeasurable (by
    filter_upwards [hle] with p hh
    rw [norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2)
  refine ⟨hk,(integral_mono_ae hk hj (hle.mono fun _ hh => hh.2)).trans_eq ?_⟩
  rw [← integral_congr_ae h₁,← integral_congr_ae h₂]
  exact (integral_integral_swap ht).symm

end DeGregorio.Shell

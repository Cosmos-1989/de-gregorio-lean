module
public import DeGregorio.FisherSum

/-!
# Capping a logarithmic pole

A uniform cap on the density gives a global integrable function.
The error made by capping an endpoint pole has an explicit integral.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher

def capped (f : ℝ → ℝ) (B x : ℝ) := min (density f x) (4*B)
def pole (s B t : ℝ) := min (s/t) (8*B)

theorem cap_int {l r C : ℝ} {g : ℝ → ℝ} (hm : Measurable g)
    (hc : 0 ≤ C) (hlr : l ≤ r) (hn : ∀ t ∈ Ioo l r, 0 ≤ g t) :
    IntervalIntegrable (fun t => min (g t) C) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr,integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (integrableOn_const (C := C) (s := Ioo l r)).integrable.mono'
    (hm.min measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (hn t ht) hc)]
  exact min_le_right _ _

theorem capped_nonneg (f : ℝ → ℝ) {B : ℝ} (hb : 0 ≤ B) (x : ℝ) :
    0 ≤ capped f B x := le_min (density_nonneg _ _) (by positivity)

theorem capped_int {f : ℝ → ℝ} (hf : Continuous f) {B l r : ℝ} (hb : 0 ≤ B) (h : l ≤ r) :
    IntervalIntegrable (capped f B) volume l r :=
  cap_int (((measurable_deriv f).pow_const 2).div hf.measurable.norm) (by positivity) h
    (fun x _ => density_nonneg _ _)

variable {s B d : ℝ}

theorem pole_integral (hs : 0 ≤ s) (hb : 0 < B) (hd : 0 < d) (he : s ≤ B*d) :
    (∫ t in (0:ℝ)..d, pole s B t) = s * (1+log d-log s+log (8*B)) := by
  rcases hs.eq_or_lt with h|h
  · subst s
    simp [pole,min_eq_left (show 0 ≤ 8*B by positivity)]
  let m := s/(8*B)
  have hp : 0 < 8*B := by positivity
  have hm : 0 < m := div_pos h hp
  have hl : m ≤ d := (div_le_iff₀ hp).mpr (by linarith [mul_pos hb hd])
  have hi : IntervalIntegrable (pole s B) volume 0 d :=
    cap_int (measurable_const.div measurable_id) hp.le hd.le
      fun t ht => div_nonneg hs ht.1.le
  have hw : m ∈ uIcc 0 d := by rw [uIcc_of_le hd.le]; exact ⟨hm.le,hl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hw))
    (hi.mono_set (uIcc_subset_uIcc hw right_mem_uIcc))]
  have h₁ : (∫ t in (0:ℝ)..m, pole s B t) = ∫ _ in (0:ℝ)..m, 8*B := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hm.le] at ht
    exact min_eq_right ((le_div_iff₀ ht.1).mpr <| by
      rw [mul_comm]; exact (le_div_iff₀ hp).mp ht.2)
  have h₂ : (∫ t in m..d, pole s B t) = ∫ t in m..d, s/(t-0) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hl] at ht
    dsimp only
    rw [sub_zero,pole,min_eq_left]
    exact (div_le_iff₀ (hm.trans_le ht.1)).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ hp).mp ht.1)
  rw [h₁,h₂,intervalIntegral.integral_const,smul_eq_mul,(pole_left hm hd s).2,
    sub_zero,sub_zero]
  unfold m
  rw [div_mul_cancel₀ _ hp.ne',log_div h.ne' hp.ne']
  ring

end DeGregorio.Fisher

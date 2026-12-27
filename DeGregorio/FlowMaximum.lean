module
public import DeGregorio.RunningLevel

/-! # Uniform estimates on a compact time interval with a single running maximum -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.RegularFlow
open Fisher

variable {w u X : Field} {T c K₀ K₁ : ℝ} (h : RegularFlow w u X T)
include h

theorem current_cont (hc : w 0 c = 0) (hk : exp 1 ≤ K₀) (K₁ : ℝ) :
    ContinuousOn (current w X c K₀ K₁) (Icc 0 T) := by
  have h₀ : 0 < K₀ := (exp_pos _).trans_le hk
  have hv := ((norm3_cont h.final.hw).const_add K₀).log (fun t =>
    (add_pos_of_pos_of_nonneg h₀ (norm3_nonneg _)).ne')
  exact ((((mass_cont h.final.hw).const_add 1).continuousOn.add (h.total_cont hc)).add
    (hv.const_mul K₁).continuousOn)

theorem running_regularity (hc : w 0 c = 0) (hk : exp 1 ≤ K₀) (K₁ : ℝ) :
    ContinuousOn (running (current w X c K₀ K₁)) (Icc 0 T) ∧
      MonotoneOn (running (current w X c K₀ K₁)) (Icc 0 T) :=
  ⟨running_cont h.time (h.current_cont hc hk _),running_mono (h.current_cont hc hk _)⟩

theorem strain_until (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁) :
    let R := running (current w X c K₀ K₁) T
    ∀ t ∈ Icc 0 T, (∀ x, |dx u t x| ≤ 36*(1+supNorm (w t))*(1+log R)) ∧
      ∀ z, w t z = 0 → |dx u t z| ≤ 48*R ∧
      (∀ x, |w t x| ≤ |x-z| * R) ∧
      ∀ x, 0 < |x-z| → |x-z| ≤ 1/4 →
        |dx u t x-dx u t z| ≤ 256*R*|x-z| * (1+|log (|x-z|)|) := by
  intro R t hs
  have hl := h.uniform_levels hc hk ht t hs
  have hvR := running_dominates (h.current_cont hc hk K₁) hs
  have hr := hl.available.trans hvR
  have hp : 1 ≤ R := (one_le_exp zero_le_one).trans (running_exp _ _)
  have hf := h.holds t hs
  have hq := (hf.hu.space_smooth.space t).continuous
  have he := hf.pu.space t
  have hv := hf.strain.self_of_nhds
  refine ⟨hl.data.strain_bound hq he hv hp hr,?_⟩
  intro z hz
  refine ⟨(hl.data.strain_zero hq he hv hz).trans (mul_le_mul_of_nonneg_left hr (by norm_num)),
    fun x => (hl.data.linear hz x).1.trans (mul_le_mul_of_nonneg_left hr (abs_nonneg _)),?_⟩
  intro x hx hu
  exact (hl.data.strain_modulus hq he hv hz rfl hx hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by norm_num)) hx.le) (by positivity))

end DeGregorio.RegularFlow

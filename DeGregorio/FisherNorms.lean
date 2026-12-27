module
public import DeGregorio.FisherGrowth

/-! # The first two gradient norms and the maximum of the profile -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Fisher

theorem optimize {E M V C : ℝ} (he : 0 < E) (hm : 0 < M)
    (hh : ∀ t : ℝ, 0 ≤ t → 2*t*V ≤ t^2*M + E + 2*t*C) :
    V ≤ √(M*E) + C := by
  have hx := sqrt_pos.mpr hm
  have hy := sqrt_pos.mpr he
  have ht : 0 < √E / √M := div_pos hy hx
  have hv := hh _ ht.le
  have hl : (√E / √M)^2*M = E := by
    rw [div_pow,sq_sqrt he.le,sq_sqrt hm.le,div_mul_cancel₀ _ hm.ne']
  have hr : √E / √M * √(M*E) = E := by
    rw [sqrt_mul hm.le,← mul_assoc,div_mul_cancel₀ _ hx.ne',← sq,sq_sqrt he.le]
  rw [hl] at hv
  apply le_of_mul_le_mul_left _ (mul_pos two_pos ht)
  linarith only [hv,hr]

theorem sup_nonneg {f : ℝ → ℝ} (hf : SmoothDatum f) : 0 ≤ supNorm f :=
  (abs_nonneg _).trans (supNorm_bound hf.1.continuous hf.2 0)

theorem global_linear {f : ℝ → ℝ} {z U : ℝ} (hp : Function.Periodic f (2*π))
    (hu : 0 ≤ U) (hg : ∀ x : ℝ, |x-z| ≤ 2*π → |f x| ≤ |x-z| * U) (x : ℝ) :
    |f x| ≤ |x-z| * U ∧ |f x| ≤ 2*π*U := by
  have hb : |f x| ≤ 2*π*U := by
    obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico two_pi_pos x z
    have hv : |y-z| ≤ 2*π := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
    rw [he]
    exact (hg y hv).trans (mul_le_mul_of_nonneg_right hv hu)
  refine ⟨?_,hb⟩
  rcases le_total |x-z| (2*π) with hx|hx
  · exact hg x hx
  exact hb.trans (mul_le_mul_of_nonneg_right hx hu)

namespace Control
variable {f : ℝ → ℝ} {B c S : ℝ} (h : Control f B c S)
include h

theorem linear {z : ℝ} (hz : f z = 0) (x : ℝ) :
    |f x| ≤ |x-z| * (budget f B c + 4*S) ∧ |f x| ≤ 2*π*(budget f B c + 4*S) :=
  global_linear h.smooth.2 (add_nonneg h.nonneg (mul_nonneg (by norm_num) h.S_nonneg))
    (fun _ hx => h.growth hz hx) x

theorem variation_period :
    variation f 0 (2*π) ≤ √(mass f*(1+budget f B c)) + 4*π*S := by
  refine optimize (add_pos_of_pos_of_nonneg one_pos h.nonneg) (mass_pos f) ?_
  intro t ht
  have hv := h.variation_le two_pi_pos.le (by simp) ht
  unfold mass
  linarith only [hv,sq_nonneg t]

theorem maximum : supNorm f ≤ √(mass f*(1+budget f B c)) + 4*π*S :=
  h.sup_le_variation.trans h.variation_period

theorem square_period :
    energy f 0 (2*π) ≤ supNorm f * budget f B c + 8*π*S^2 := by
  refine (h.energy_le two_pi_pos.le (by simp)
    (fun x _ => supNorm_bound h.smooth.1.continuous h.smooth.2 x)).trans_eq ?_
  ring

end Control
end DeGregorio.Fisher

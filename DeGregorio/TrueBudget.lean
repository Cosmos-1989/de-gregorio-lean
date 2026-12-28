module
public import DeGregorio.InitialPrice

/-! # Uniform mass and integrated production bounds on the full regular interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

/-- The strain bounds are exactly the rootwise consequences of the
running maximum. -/
structure Stage (w u X : Field) (T U R : ℝ) : Prop where
  flow : RegularFlow w u X T
  short : Short w T
  start : ∀ z, w 0 z = 0 → |dx u 0 z| ≤ U
  upper : ∀ t ∈ Icc 0 T, ∀ z, w 0 z = 0 → dx u t (X t z) ≤ 48*R
  modulus : ∀ z, w 0 z = 0 → Modulus u X T z R

variable {w u X : Field} {T U R : ℝ}

theorem Stage.shrink (h : Stage w u X T U R) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Stage w u X t U R :=
  ⟨h.flow.shrink ht,h.short.shrink ht.2,h.start,
    fun s hs => h.upper s (Icc_subset_Icc_right ht.2 hs),
    fun z hz => (h.modulus z hz).shrink ht.2⟩

theorem stage_level (h : RegularFlow w u X T) (hs : Short w T)
    {c K₀ K₁ : ℝ} (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (ht : Fisher.coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
    (hu : ∀ z, w 0 z = 0 → |dx u 0 z| ≤ U) :
    Stage w u X T U (Fisher.running (Fisher.current w X c K₀ K₁) T) := by
  refine ⟨h,hs,hu,?_,fun _ hz => modulus_of_level h hc hk ht hz⟩
  intro t hy z hz
  exact (le_abs_self _).trans (((h.strain_until hc hk ht t hy).2 _
    (((h.shrink hy).zero_iff z).mpr hz)).1)

namespace Plan
variable (p : Plan (w 0) U) (h : Stage w u X T U R)
include h

theorem setup (hr : p.threshold ≤ R) :
    Setup w u X T p.B p.C R p.a p.S (p.H*L R^3) (p.H*size R) := by
  have h₀ := p.threshold_ge.trans hr
  have h₁ : 1 ≤ R := by linarith only [h₀]
  have hu : p.H ≤ p.H*L R^3 := le_mul_of_one_le_right (zero_le_one.trans p.H_one)
    (one_le_pow₀ (le_add_of_nonneg_right (log_nonneg h₁)))
  have hp := powers h₁ p.H_one
  refine ⟨h.flow,h.short,⟨h₀,p.constant,p.seed⟩,(le_max_left _ _).trans hr,
    p.profile,p.small,?_,p.slopes,p.slope_one,p.slope_price.trans hu,
    mul_le_mul_of_nonneg_right p.test ?_,hp.1,hp.2,h.upper,h.modulus⟩
  · intro z hz
    have hv := pow_le_pow_left₀ (abs_nonneg _) (h.start z hz) 2
    rw [sq_abs] at hv
    exact (mul_le_mul_of_nonneg_left hv two_pos.le).trans p.strain
  exact pow_nonneg (zero_le_one.trans (le_add_of_nonneg_right (log_nonneg h₁))) _

theorem joint (hr : p.threshold ≤ R) :
    ordered (w T) (cutoff R) + (∫ t in (0:ℝ)..T, cost w u t)/2 ≤ p.price*size R := by
  have h₀ := p.threshold_ge.trans hr
  have ht := h.short.1.trans (Flat.horizon_bounds _).2.1
  exact ((p.setup h hr).balance p.pay (cutoff_fine h₀)
    (cutoff_lip h₀ ((le_max_right _ _).trans hr))).trans (p.price_le hr (by linarith only [ht]))

theorem production (hr : p.threshold ≤ R) :
    (∫ t in (0:ℝ)..T, cost w u t) ≤ 2*p.price*size R := by
  obtain ⟨_,pt⟩ := profile_of_smooth h.flow.profile_final
  have hn := ordered_pos pt (cutoff_fine (p.threshold_ge.trans hr)).pos
  linarith only [hn,p.joint h hr]

theorem retained (hr : p.threshold ≤ R) : ordered (w T) (cutoff R) ≤ p.price*size R := by
  have hn := intervalIntegral.integral_nonneg (f := cost w u) (μ:=volume)
    h.flow.time (fun _ ht => zero_le_one.trans (cost_bounds h.flow ht).2)
  linarith only [hn,p.joint h hr]

def massPrice {f : ℝ → ℝ} (q : Plan f U) :=
  2 + 2*(2*π*Fourier.mean f)^2 + 8*(4*π)^4*q.price

theorem pointwise (hr : p.threshold ≤ R) (t : ℝ) (ht : t ∈ Icc 0 T) :
    Fisher.mass (w t)^2 ≤ p.massPrice*size R := by
  have hi := h.shrink ht
  have h₀ := p.threshold_ge.trans hr
  have hp := cutoff_fine h₀
  have hv := square_mass hi.flow.profile_final hp.pos (by linarith only [hp.cap,pi_gt_three])
  rw [hi.flow.mean] at hv
  have hw := le_mul_of_one_le_right
    (show 0 ≤ 2+2*(2*π*Fourier.mean (w 0))^2 by positivity)
    (size_one (by linarith only [h₀] : 1 ≤ R))
  unfold massPrice
  linarith only [hw,hv,mul_le_mul_of_nonneg_left (p.retained hi hr)
    (show 0 ≤ 8*(4*π)^4 by positivity)]

theorem integrated_mass (hr : p.threshold ≤ R) :
    (∫ t in (0:ℝ)..T, Fisher.mass (w t)^3) ≤ 4*p.G*p.price*size R := by
  have hg := zero_lt_one.trans_le p.pay.large
  have hm : IntervalIntegrable (fun t => Fisher.mass (w t)^3) volume 0 T :=
    ((Fisher.mass_cont h.flow.final.hw).pow 3).intervalIntegrable
    (μ:=volume) 0 T
  have hc := (cost_cont h.flow).intervalIntegrable_of_Icc (μ:=volume) h.flow.time
  have hi := intervalIntegral.integral_mono_on h.flow.time hm (hc.const_mul (2*p.G)) (by
    intro t ht
    have hv := h.flow.shrink ht
    have hp := p.pay.cubic _ hv.profile_final hv.mean
    have hq := (cost_bounds h.flow ht).1
    linarith only [hp,mul_le_mul_of_nonneg_left hq hg.le])
  rw [intervalIntegral.integral_const_mul] at hi
  linarith only [hi,mul_le_mul_of_nonneg_left (p.production h hr) hg.le]

end Plan
end DeGregorio.Material

module
public import DeGregorio.ContractionCost
public import DeGregorio.TrueCost
public import DeGregorio.FarPairs

/-! # Integrated ordered energy for the unmodified solution -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

variable {w u X : Field} {T B C R a S K Y P G b : ℝ}

/-- A choice of constants made at the initial time. -/
structure Tariff (m B G P : ℝ) : Prop where
  cubic : ∀ f : ℝ → ℝ, SmoothDatum f → Fourier.mean f = m →
    Fisher.mass f^3 ≤ G * (1 + (Ray.dissipation f).toReal)
  large : 1 ≤ G
  constant : 1 ≤ P
  pays : (G+1)*(B*(2*π)) ≤ P

theorem tariff (m B : ℝ) : ∃ G P, Tariff m B G P := by
  obtain ⟨G,hg,hc⟩ := cubic_constant m
  exact ⟨G,max 1 ((G+1)*(B*(2*π))),hc,hg,le_max_left _ _,le_max_right _ _⟩

namespace Setup
variable (h : Setup w u X T B C R a S K Y)
include h

theorem flux (p : Tariff (Fourier.mean (w 0)) B G P) :
    mainTerm (w 0) (up u X T) ≤ fee P S * Y + Material.cost w u T/2 := by
  have ht := h.flow.time
  have hc := (cost_bounds h.flow (right_mem_Icc.mpr ht)).2
  have hv := spend_bound h.flow p.large p.cubic (right_mem_Icc.mpr ht)
  have hh := (h.sum_price p.constant).2
  change P * (∑' z, coefficient (w 0) (up u X T) z) ≤ _ at hh
  have hG := p.large
  have hp := zero_lt_one.trans_le p.constant
  have hB := mul_pos h.init.pos two_pi_pos
  have h₁ : B*(2*π) ≤ P :=
    (le_mul_of_one_le_left hB.le (show 1 ≤ G+1 by linarith)).trans p.pays
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (fee_pos p.constant h.slope_one).le (zero_le_one.trans (h.k_one.trans h.cost)))
  have h₃ := mul_le_mul_of_nonneg_right p.pays (zero_le_one.trans hc)
  have h₄ := mul_le_mul_of_nonneg_right hv hB.le
  apply le_of_mul_le_mul_left _ hp
  unfold mainTerm
  linarith only [hh,h₂,h₃,h₄,mul_pos hp (zero_lt_one.trans_le hc),
    mul_pos (fee_pos p.constant h.slope_one) (mul_pos
      (zero_lt_one.trans_le (h.k_one.trans h.cost)) hp)]

theorem rate_bound (p : Tariff (Fourier.mean (w 0)) B G P) :
    rate (w T) (u T) + Material.cost w u T/2 ≤ 1 + fee P S*Y + mainTerm (w 0) (down u X T) := by
  linarith only [h.flux p,split_rate h.flow (right_mem_Icc.mpr h.flow.time)]

theorem balance (p : Tariff (Fourier.mean (w 0)) B G P) (k : Fine R b)
    (hb : 32*B*b ≤ 1) :
    ordered (w T) b + (∫ t in (0:ℝ)..T, Material.cost w u t)/2 ≤
      energy (w 0) + allowance (w 0) b + T*(1+fee P S * Y) := by
  have ht := h.flow.time
  have h₀ := h.short.1.trans (Flat.horizon_bounds _).2.1
  have hl := retained_energy h.flow (by linarith only [h₀]) k (true_carried h.flow)
    h.init hb (fun z hz => h.modulus z (slope_positive hz).2.1)
  have ha := (rate_cont h.flow).intervalIntegrable_of_Icc (μ:=volume) ht
  have hc := (cost_cont h.flow).intervalIntegrable_of_Icc (μ:=volume) ht
  have hd := (sum_cont h.init (down_cont h.flow)).intervalIntegrable (μ:=volume) 0 T
  have hi := intervalIntegral.integral_mono_on ht (ha.add (hc.div_const 2))
    ((intervalIntegrable_const (c:=1+fee P S * Y)).add hd)
    (fun t hs => (h.shrink hs).rate_bound p)
  rw [intervalIntegral.integral_add ha (hc.div_const 2),
    intervalIntegral.integral_add intervalIntegrable_const hd,intervalIntegral.integral_const,
    intervalIntegral.integral_div,sub_zero,smul_eq_mul,← (advected h.flow).energy_change] at hi
  linarith only [hi,hl]

end Setup
end DeGregorio.Material

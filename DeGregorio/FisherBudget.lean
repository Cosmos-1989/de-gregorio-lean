module
public import DeGregorio.FisherCap
public import DeGregorio.ArcPartition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The regular part of the Fisher budget for a whole period -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Fisher

def budget (f : ℝ → ℝ) (B c : ℝ) :=
  information f c + (1+|log (8*B)|) * chargeSum f c

theorem capped_periodic {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (B : ℝ) :
    Function.Periodic (capped f B) (2*π) := by
  intro x
  rw [capped,capped,density,density,hp x,periodic_deriv hp x]

theorem capped_zero {f : ℝ → ℝ} {B x : ℝ} (hb : 0 ≤ B) (hx : f x = 0) :
    capped f B x = 0 := by
  unfold capped density
  rw [hx,abs_zero,div_zero,min_eq_left (by positivity)]

theorem capped_budget {f : ℝ → ℝ} {B c : ℝ} (hf : SmoothDatum f) (h : Flux.Profile f B)
    (hc : f c = 0) : (∫ x in c..(c+2*π), capped f B x) ≤ budget f B c := by
  have hi := capped_int h.diff.continuous h.pos.le
    (le_add_of_nonneg_right (a := c) two_pi_pos.le)
  have ht := sum_integrals h.diff.continuous hf.2 hc hi (fun _ h₀ => capped_zero h.pos.le h₀)
  have hs := summable_abs_iff.mp (parts_sum hf c)
  have he := endpoints_sum hf c
  have hu := he.mul_left (1+|log (8*B)|)
  have hle := ht.summable.tsum_le_tsum (fun z => z.property.1.capped_bound h) (hs.add hu)
  rwa [ht.tsum_eq,hs.tsum_add hu,tsum_mul_left] at hle

theorem window_le_period {g : ℝ → ℝ} (hp : Function.Periodic g (2*π))
    (hn : ∀ x, 0 ≤ g x) (hi : ∀ l r, l ≤ r → IntervalIntegrable g volume l r)
    (c : ℝ) {l r : ℝ} (hlr : l ≤ r) (hd : r-l ≤ 2*π) :
    (∫ t in l..r, g t) ≤ ∫ t in c..(c+2*π), g t := by
  rw [← hp.intervalIntegral_add_eq l c]
  exact intervalIntegral.integral_mono_interval le_rfl hlr (by linarith)
    (Eventually.of_forall hn) (hi _ _ (le_add_of_nonneg_right two_pi_pos.le))

theorem subinterval_budget {f : ℝ → ℝ} {B c l r : ℝ} (hf : SmoothDatum f)
    (h : Flux.Profile f B) (hc : f c = 0) (hlr : l ≤ r) (hd : r-l ≤ 2*π) :
    (∫ t in l..r, capped f B t) ≤ budget f B c :=
  (window_le_period (capped_periodic hf.2 B) (capped_nonneg f h.pos.le)
    (fun _ _ h₁ => capped_int h.diff.continuous h.pos.le h₁) c hlr hd).trans (capped_budget hf h hc)

theorem budget_nonneg {f : ℝ → ℝ} {B c : ℝ} (hf : SmoothDatum f)
    (h : Flux.Profile f B) (hc : f c = 0) : 0 ≤ budget f B c :=
  (intervalIntegral.integral_nonneg (le_add_of_nonneg_right two_pi_pos.le)
    (fun x _ => capped_nonneg f h.pos.le x)).trans (capped_budget hf h hc)

end DeGregorio.Fisher

module
public import DeGregorio.ShortPairs
public import DeGregorio.BudgetEstimate

/-! # Short pairs controlled by a single Fisher level -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher


open scoped ContDiff

theorem cubic_pairs {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (2*π))
    {c S K₀ K₁ r : ℝ} (hc : f c = 0) (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) (hr : r ∈ Ioc (0:ℝ) 1) :
    (∫ x in (0:ℝ)..2*π, max (f x) 0 * max (-f (x+r)) 0) ≤
      (level f c K₀ K₁ + 4*chargeSum f c)*level f c K₀ K₁*r^3 := by
  have h := level_data hf hp hc hs hk ht
  have hi := h.data.short_pairs hr.1 (by linarith only [hr.2,pi_gt_three])
  have hn := h.data.nonneg
  have hv := h.data.S_nonneg
  have he := hr.1
  have hh := h.one
  have hh' := charges_nonneg f c
  exact hi.trans ((mul_le_mul (add_le_add (show budget f (curvature f) c ≤ level f c K₀ K₁ by linarith only [hv,h.available]) le_rfl)
    (mul_le_mul_of_nonneg_right h.available (by positivity))
    (by positivity) (by positivity)).trans_eq (by ring))

end DeGregorio.Fisher

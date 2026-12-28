module
public import DeGregorio.AdaptiveLedger

/-! # From a rough signal bound to a sublinear same-sign integral -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow Boost StrainTime


namespace Seed
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)
variable {C : ℝ} {V : ℝ → ℝ} (hc : 1 ≤ C) (i : Improved u X T z R C V)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)

variable {W B : ℝ} {n : ℕ} (cover : Covered w X T z W n)
    (hb : 0 ≤ B) (hu : (∫ t in (0:ℝ)..T, V t) ≤ B*roughSize R)

include h e hr hc i hv hn cover hb hu

theorem fine_source :
    IntervalIntegrable (activeSource w X z) volume 0 T ∧
    (∫ s in (0:ℝ)..T, activeSource w X z s) ≤ d.fineConstant W C B n * fineSize R := by
  obtain ⟨v,a⟩ := d.witness h e hr
  have tr := d.trial h e hr a cover (d.fine_weight (C:=C) hr)
  have ts (t) (ht : t ∈ Icc 0 T) := d.fine_at h e hr hc i hv hn a W n ht
  have hp : 1 ≤ R := by linarith only [e.level]
  have hx := base_one hp
  have hl := d.budget_lift hr hb
  have hd := (d.auxiliary e hr a).trans (mul_le_mul_of_nonneg_right hl.1
    (pow_nonneg (zero_le_one.trans hx) _))
  have hp' := (d.paid hr h e).increase hp hl.1
  have ht (t) (ht : t ∈ Icc 0 T) : 0 < inverseScale (base R) (along X (dx u) z) V t :=
    zero_lt_one.trans_le (d.adaptive_strip h e hr hc i hv hn ht).1
  refine ⟨tr.integrable (tr.curve.scale_cont hv _) ht ts,?_⟩
  exact (tr.improved hx hp'.one hp'.start hp'.price hp'.first hp'.square
    (fun s hs => h.upper s hs z d.zero) hv hn (hu.trans hl.2) hp'.masses hd ts).trans
    (d.fine_size hr hb)

end Seed
end DeGregorio.Material

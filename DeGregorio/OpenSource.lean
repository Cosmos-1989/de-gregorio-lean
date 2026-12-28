module
public import DeGregorio.RestartLevel
public import DeGregorio.RoughSource

/-! # The same-sign integral up to each regular time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Material Fisher


variable {f : ℝ → ℝ} {U z W : ℝ} {n : ℕ}
variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)

theorem Material.Seed.use_rough {p : Plan f U} (d : Seed p z)
    {R : ℝ} (hi : w 0 = f) (h : Stage w u X T U R)
    (e : Spread w u X T z R) (hr : d.threshold ≤ R) (a : Covered w X T z W n) :
    IntervalIntegrable (activeSource w X z) volume 0 T ∧
    (∫ s in (0:ℝ)..T, activeSource w X z s) ≤ d.roughConstant W n * roughSize R := by
  subst f
  exact d.rough h e hr a

theorem Segment.source_eq (p : Segment w u X t) (z : ℝ) :
    EqOn (activeSource p.W p.Y z) (activeSource w X z) (uIcc 0 t) := by
  rw [uIcc_of_le p.regular.time]
  intro s hs
  change (∫ a, Shell.interaction (p.W s) (p.Y s z) a ∂Ray.quadrant) =
    ∫ a, Shell.interaction (w s) (X s z) a ∂Ray.quadrant
  rw [p.hw s hs,p.hx s hs]

include b
theorem Restart.rough (hz : z ∈ exceptional w X T) :
    ∃ A C : ℝ, 1024 ≤ A ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T,
    A ≤ scaleAt w X c K₀ K₁ t →
      IntervalIntegrable (activeSource w X z) volume 0 t ∧
      (∫ s in (0:ℝ)..t, activeSource w X z s) ≤ C * roughSize (scaleAt w X c K₀ K₁ t) := by
  obtain ⟨p⟩ := plan b.datum (startCost u)
  have hi := b.before.isolated b.short hz
  obtain ⟨d⟩ := seed p b.datum hi
  obtain ⟨M,hm,ho⟩ := b.before.covered b.short
  let n := Pieces.number (w 0) (exceptional w X T) z
  let A := max d.threshold (4*chargeSum (w 0) c)
  have hA : 1024 ≤ A := (d.scale (le_max_left _ _)).big
  refine ⟨A,d.roughConstant M n,hA,d.rough_nonneg M n,fun s hs hr => ?_⟩
  obtain ⟨r⟩ := b.before.segment s hs
  have hc := r.covered hs hi.1 (b.before.sparse b.short) hm ho
  have he := b.spread hz hs r (hA.trans hr) ((le_max_right _ _).trans hr)
  have hv := d.use_rough r.w₀ (b.stage hs r) he ((le_max_left _ _).trans hr) hc
  rw [← intervalIntegral.integral_congr (r.source_eq z)]
  exact ⟨hv.1.congr_uIoo ((r.source_eq z).mono uIoo_subset_uIcc_self),hv.2⟩

end DeGregorio

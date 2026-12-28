module
public import DeGregorio.AdaptiveSource
public import DeGregorio.OpenSource

/-! # A gain uniform in the regular time and the chosen majorant -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Material Fisher Boost


variable {f : ℝ → ℝ} {U z W B C : ℝ} {n : ℕ}
variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)

theorem Material.Seed.use_fine {p : Plan f U} (d : Seed p z)
    {R : ℝ} (hi : w 0 = f) (h : Stage w u X T U R)
    (e : Spread w u X T z R) (hr : d.threshold ≤ R) (a : Covered w X T z W n)
    {V : ℝ → ℝ} (hc : 1 ≤ C) (i : Improved u X T z R C V)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hb : 0 ≤ B) (hu : (∫ t in (0:ℝ)..T, V t) ≤ B*roughSize R) :
    IntervalIntegrable (activeSource w X z) volume 0 T ∧
    (∫ s in (0:ℝ)..T, activeSource w X z s) ≤ d.fineConstant W C B n * fineSize R := by
  subst f
  exact d.fine_source h e hr hc i hv hn a hb hu

include b

theorem Restart.fine (hz : z ∈ exceptional w X T) (hb : 0 ≤ B) :
    ∃ A C : ℝ, 1024 ≤ A ∧ 0 ≤ C ∧ ∀ t ∈ Ico 0 T,
    A ≤ scaleAt w X c K₀ K₁ t → ∀ V : ℝ → ℝ, ContinuousOn V (Icc 0 t) →
    (∀ s ∈ Icc 0 t, current w X c K₀ K₁ s ≤ V s) →
    (∀ s ∈ Icc 0 t, signal (w s) (X s z) (V s)) →
    (∫ s in (0:ℝ)..t, V s) ≤ B * roughSize (scaleAt w X c K₀ K₁ t) →
      IntervalIntegrable (activeSource w X z) volume 0 t ∧
      (∫ s in (0:ℝ)..t, activeSource w X z s) ≤ C * fineSize (scaleAt w X c K₀ K₁ t) := by
  obtain ⟨p⟩ := plan b.datum (startCost u)
  have hi := b.before.isolated b.short hz
  obtain ⟨d⟩ := seed p b.datum hi
  obtain ⟨M,hm,ho⟩ := b.before.covered b.short
  let n := Pieces.number (w 0) (exceptional w X T) z
  let A := max d.threshold (4*chargeSum (w 0) c)
  let E := intensity M (supNorm (deriv (w 0))) n
  have hA : 1024 ≤ A := (d.scale (le_max_left _ _)).big
  have hE : 1 ≤ E := intensity_one (sup_nonneg b.datum.derivative) M n
  refine ⟨A,d.fineConstant M E B n,hA,d.fine_nonneg M E B n,fun s hs hr V hv hl hd hu => ?_⟩
  obtain ⟨r⟩ := b.before.segment s hs
  have hc := r.covered hs hi.1 (b.before.sparse b.short) hm ho
  have he := b.spread hz hs r (hA.trans hr) ((le_max_right _ _).trans hr)
  have hz' : r.W 0 c = 0 := by rw [r.w₀]; exact b.root
  have hk : Fisher.coefficient (r.W 0) c (supNorm (deriv (r.W 0))) ≤ K₁ := by
    rw [r.w₀]; exact b.coefficient
  have ht (v) (hh : v ∈ Icc 0 s) : current r.W r.Y c K₀ K₁ v ≤ V v :=
    (r.levels_eq c K₀ K₁ hh).le.trans (hl _ hh)
  have hn (v) (hh : v ∈ Icc 0 s) : 0 ≤ V v :=
    zero_le_one.trans ((r.regular.uniform_levels hz' b.big hk v hh).one.trans (ht v hh))
  have hm' := along_flow he (by rw [r.w₀]; exact hi.1) hz' b.big hk
    (r.maximum_eq c K₀ K₁ (right_mem_Icc.mpr hs.1)).le hc ht (fun v hh => by
      rw [r.hw v hh,r.hx v hh]; exact hd v hh)
  rw [r.w₀] at hm'
  have hg := d.use_fine r.w₀ (b.stage hs r) he ((le_max_left _ _).trans hr) hc hE hm' hv hn hb hu
  rw [← intervalIntegral.integral_congr (r.source_eq z)]
  exact ⟨hg.1.congr_uIoo ((r.source_eq z).mono uIoo_subset_uIcc_self),hg.2⟩

end DeGregorio

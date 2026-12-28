module
public import DeGregorio.InternalPole

/-! # A minorant on the quadrant gives a lower bound on the strain work -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment Line


variable {l P R H : ℝ} {v b : ℝ → ℝ}

theorem external_comparison (hb : Flux.Test b P) (h₀ : b 0 = 0) (hv : Compact v R H)
    (he : ∀ t ∈ Ioo (0:ℝ) l, v t = b t) (hz : ∀ t, l ≤ t → v t = 0)
    (hw : IntegrableOn (action v (transform b)) (Ioi 0)) {F : ℝ × ℝ → ℝ}
    (hf : Integrable F quadrant)
    (hl : ∀ r s : ℝ, 0 < r → 0 < s → F (r,s) ≤ externalPair v b r s) :
    (D (profile (3/2) v)).toReal + 2 * (∫ q, F q ∂quadrant) ≤
      2 * ∫ r in Ioi (0:ℝ), action v (transform b) r := by
  obtain ⟨_,y,_,hp,hi,hD⟩ := one_pv v hv.cont hv.pos hv.right (hv.left 0 le_rfl)
    hv.nonneg (fun x z _ _ => hv.lip x z)
  have hm : ∀ᵐ r ∂ray, (∫ s, F (r,s) ∂ray) ≤ action v (transform b) r + v r*y r := by
    filter_upwards [hf.prod_right_ae,ae_restrict_mem measurableSet_Ioi] with r hr hr'
    obtain ⟨ht,ht'⟩ := internal_pole hb h₀ hv.cont he hz hr' (hi := hp r hr')
    rw [← ht']
    exact integral_mono_ae hr ht.integrable
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => hl r s hr' hs)
  have hh := integral_mono_ae hf.integral_prod_left (hw.integrable.add hi.integrable) hm
  rw [← integral_prod F hf] at hh
  simp only [Pi.add_apply] at hh
  rw [integral_add hw hi] at hh
  linarith only [hh,hD]

end DeGregorio.Local

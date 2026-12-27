module
public import DeGregorio.SourceComparison
public import DeGregorio.IteratedPV

/-! # Integrating the one-sided bracket bound at a fixed outer point -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Flux
open Line Ray

def action (f : ℝ → ℝ) (y m r : ℝ) :=
  m * (bracket (periodicH f) (y-r) r / r^4 * f (y-r))

def rayCost (f : ℝ → ℝ) (y m : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal m * D (profile (5/2) (fun s => f (y-s)))

namespace Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem ray_pv {d y : ℝ} (hd : 0 < d) (hg : ∀ s, |s| ≤ d → f (y-s) = 0) :
    let φ := fun s => f (y-s)
    D (profile (5/2) φ) ≠ ⊤ ∧ ∃ g : ℝ → ℝ,
      (∀ r, 0 < r → IsPV (fun s => φ s * rawPair r s) r (g r)) ∧
      IntegrableOn (fun r => φ r * g r) (Ioi 0) ∧
      (∫ r in Ioi (0:ℝ), φ r * g r) = -(D (profile (5/2) φ)).toReal := by
  have hc : Continuous (fun s => f (y-s)) := h.cont.comp (continuous_const.sub continuous_id)
  obtain ⟨hD,g,_,hp,hi,he⟩ := pair_pv (fun s => f (y-s)) hc hd
    (fun s hs => hg s (by rw [abs_of_nonneg hs.1]; exact hs.2))
    (fun _ => h.bound _) h.nonneg (fun s t _ _ => by
      refine (h.lip _ _).trans_eq ?_
      rw [sub_sub_sub_cancel_left,abs_sub_comm])
  refine ⟨hD,g,hp,hi,?_⟩
  linarith only [he]

theorem action_bound {m y : ℝ} (hf : ∀ x, 0 ≤ f x) (hm : 0 ≤ m)
    (hg : 0 < m → ∃ d : ℝ, 0 < d ∧ ∀ s, |s| ≤ d → f (y-s) = 0)
    (hi : IntegrableOn (action f y m) (Ioi 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ rayCost f y m = ENNReal.ofReal B ∧
      B ≤ -(π * ∫ r in Ioi (0:ℝ), action f y m r) := by
  rcases hm.eq_or_lt with he|hp
  · subst m
    exact ⟨0,le_rfl,by simp [rayCost],by simp [action]⟩
  obtain ⟨d,hd,hg⟩ := hg hp
  obtain ⟨hD,g,hp',hj,he⟩ := h.ray_pv hd hg
  let A := D (profile (5/2) (fun s => f (y-s)))
  refine ⟨m*A.toReal,mul_nonneg hm ENNReal.toReal_nonneg,?_,?_⟩
  · rw [rayCost,ENNReal.ofReal_mul hm,ENNReal.ofReal_toReal hD]
  have hle := integral_mono_ae hi.integrable
    (hj.integrable.const_mul (m * π⁻¹)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (h.source_comparison hf hd hg hr (hp' r hr)) (hf (y-r))) hm).trans_eq ?_
      ring)
  rw [integral_const_mul,he] at hle
  have hv := mul_le_mul_of_nonneg_left hle pi_pos.le
  rw [← mul_assoc,show π*(m*π⁻¹) = m by field_simp,mul_neg] at hv
  exact le_neg.mpr hv

end Test
end DeGregorio.Flux

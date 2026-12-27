module
public import DeGregorio.HardyTurns

/-! # A single Fisher budget for both rays -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Hardy
open Fisher Moment

variable {f : ℝ → ℝ} {B a c z : ℝ}

theorem line (hf : SmoothDatum f) (hp : Flux.Profile f B) (hz : f z = 0)
    (hc : f c = 0) (ha : 0 ≤ a) (hd : a ≤ |deriv f z| / B) (he : a = 0 → deriv f z = 0) :
    IntegrableOn (fun x => |f (z+x)| / x^2) {x | a < |x|} ∧
    max |value f z| (∫ x in {x | a < |x|}, |f (z+x)| / x^2) ≤
      budget f B c + 2 * |deriv f z| * (5+|log (|deriv f z| / B)|+|log a|) + 2*mass f := by
  have h (ε : ℝ) (hε : direction ε) :
      IntegrableOn (weight (oriented ε f z)) (Ioi a) ∧
      max |finite (oriented ε f z)| (∫ t in Ioi a, weight (oriented ε f z) t) ≤
        (∫ t in (0:ℝ)..π, capped (oriented ε f z) B t) +
        |deriv f z| * (5+|log (|deriv f z| / B)|+|log a|) + mass f := by
    have hs := oriented_deriv hε hf z 0
    rw [mul_zero,add_zero] at hs
    have ht := both (oriented_data hε hf z) (profile hf hp hε z) (oriented_zero hz) ha
      (by rw [start,hs]; exact hd) (by rw [hs]; exact he)
    rwa [start,hs,mass_eq hf hε z] at ht
  obtain ⟨hi,hj,hr,hl⟩ := turns (g:=fun x => |f (z+x)| / x^2)
    (G:=fun ε => weight (oriented ε f z)) ha (fun ε hε => (h ε hε).1)
    (fun ε hε x _ => by rcases hε with rfl|rfl <;> simp [weight,oriented])
  obtain ⟨hk,hu⟩ := split_line ha hi hj
  obtain ⟨hr₁,hr₂⟩ := max_le_iff.mp (h _ right).2
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp (h _ left).2
  refine ⟨hk, max_le ((abs_add_le _ _).trans ?_) ?_⟩
  · linarith only [hr₁,hl₁,full_cap hf hp hc z]
  · rw [← hu,← hr,← hl]
    linarith only [hr₂,hl₂,full_cap hf hp hc z]

end DeGregorio.Hardy

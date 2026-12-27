module
public import DeGregorio.HilbertRepresentation

/-! # The universal-cover formula at every point of the circle -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio

theorem Flux.Half.scale {f : ℝ → ℝ} {P : ℝ} (h : Flux.Half f P) (c : ℝ) :
    Flux.Half (fun x => c * f x) (|c| * P) := by
  refine ⟨h.cont.const_mul _,mul_nonneg (abs_nonneg _) h.nonneg,fun x => ?_,
    fun x y hxy => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.modulus x y hxy) (abs_nonneg _)

theorem Flux.Test.periodicH_half {f : ℝ → ℝ} {P : ℝ} (h : Flux.Test f P) :
    Flux.Half (Line.periodicH f) (|π⁻¹| * Line.oscillationCost P) :=
  h.transform_half.scale _

namespace Line

theorem periodic_hilbert (f : ℝ → ℝ) {P : ℝ} (hc : Continuous f)
    (hp : Function.Periodic f (2*π)) (hP : 0 ≤ P) (hb : ∀ x, |f x| ≤ P)
    (hl : ∀ x y : ℝ, |f x - f y| ≤ P * |x-y|) :
    let realizes := fun g : ℝ → ℝ => Continuous g ∧ Function.Periodic g (2*π) ∧
      ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (g x : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k
    ∃ g : ℝ → ℝ, realizes g ∧ (∀ v, realizes v → v = g) ∧
      (∀ b : ℝ, 0 < b → ∀ x : ℝ,
        |π*g x - ∫ t in (0:ℝ)..b, (f (x-t)-f (x+t))/t| ≤ 2*(2*P*(2*π))/b) ∧
      (∃ C : ℝ, 0 ≤ C ∧ (∀ x, |g x| ≤ C) ∧
        ∀ x y, |x-y| ≤ 1 → |g x - g y| ≤ C * √|x-y|) := by
  have h : Flux.Test f P := ⟨hc,hp,hP,hb,hl⟩
  have hs := h.periodicH_half
  refine ⟨periodicH f,⟨h.periodicH_cont,h.periodicH_periodic,h.periodicH_hilbert⟩,
    fun v hv => h.identify hv.1 hv.2.1 hv.2.2,fun b hr x => ?_,
    _,hs.nonneg,hs.bound,hs.modulus⟩
  rw [periodicH,mul_inv_cancel_left₀ pi_ne_zero]
  exact h.approximation x hr

end Line
end DeGregorio

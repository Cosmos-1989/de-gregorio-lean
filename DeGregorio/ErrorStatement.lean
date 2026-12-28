module
public import DeGregorio.InsertAccuracy

/-! # Error estimate with an inner cutoff at the inverse twentieth power -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


open scoped ContDiff

theorem source_error (w v Q : ℝ → ℝ) (hw : ContDiff ℝ ∞ w)
    (pw : Function.Periodic w (2*π)) (hv : ContDiff ℝ ∞ v)
    (pv : Function.Periodic v (2*π)) (hq : Continuous Q) (pq : Function.Periodic Q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (Q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => ((w x - v x : ℝ) : ℂ)) k)
    (K R : ℝ) (hk : 1 ≤ K) (hr : 1024 ≤ R)
    (hm : ∀ r ∈ Ioc (0:ℝ) 1,
      (∫ x in (0:ℝ)..2*π, max (v x) 0 * max (-v (x+r)) 0) ≤ K*R^2*r^3)
    (ha : ∀ x, |w x-v x| * (1+log R) ≤ K)
    (he : ∀ x y, |x-y| ≤ 1 → |(w x-v x)-(w y-v y)| ≤ K*R*√|x-y|) :
    let ε := ((R^10)⁻¹)^2
    let W := fun x r => (Q x+Q (x+r)-2/r*(∫ b in x..x+r, Q b)) *
      (max (v x) 0 * max (-v (x+r)) 0)/r^4
    let P := ∫ x in (0:ℝ)..2*π, max (v x) 0 * ∫ r in Ioi ε, max (-v (x+r)) 0 / r^4
    Integrable (Function.uncurry W)
      ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume.restrict (Ioi 0))) ∧
    |∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), W x r| ≤ 640*K^2 + 160*K*P := by
  have hl : 1 ≤ 1+log R := le_add_of_nonneg_right (log_nonneg (by linarith))
  have h : Accuracy w v K R := by
    refine ⟨hk,hr,hm,ha,hw.continuous.sub hv.continuous,
      mul_nonneg (by linarith) (by linarith),fun x => ?_,he⟩
    exact ((le_mul_of_one_le_right (abs_nonneg _) hl).trans (ha x)).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))
  obtain ⟨_,p⟩ := profile_of_smooth (f:=v) ⟨hv,pv⟩
  obtain ⟨_,t⟩ := test_of_smooth (g:=fun x => w x-v x) ⟨hw.sub hv,pw.sub pv⟩
  have hi := p.product t.periodicH_half
  rw [← t.identify hq pq hh] at hi
  exact ⟨hi,h.interior_bound ⟨hw,pw⟩ ⟨hv,pv⟩ hq pq hh hi⟩

end DeGregorio.Material

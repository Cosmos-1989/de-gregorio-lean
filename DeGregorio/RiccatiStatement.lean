module
public import DeGregorio.StrainPayment

/-! # Weighted averaging and the improved radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

theorem weighted_averaging {T m R : ℝ} {Q P V : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ Q t) (hr : ∀ t ∈ Icc 0 T, Q t ≤ R)
    (hp : ContinuousOn P (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2+m^2)/2-P t) t)
    (hv : ContinuousOn V (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, 0 ≤ V t) :
    let H := fun s => 1 + ∫ v in (0:ℝ)..s, V v / ((Q s)⁻¹ + (s-v))
    ContinuousOn H (Icc 0 T) ∧
    (∀ s ∈ Icc 0 T, 1 ≤ H s ∧ ∀ l, (Q s)⁻¹ ≤ l →
      (∫ v in max 0 (s-l)..s, V v)/l ≤ 2*(H s - 1)) ∧
    (∫ s in (0:ℝ)..T, (1+P s)/Q s) ≤ log (Q 0)+(2+m^2)*T+(∫ s in (0:ℝ)..T, Q s) ∧
    (∫ s in (0:ℝ)..T, (1+P s)/Q s^2) ≤ 1+(2+m^2)*T ∧
    (∫ s in (0:ℝ)..T, (1+P s)/Q s^2 * H s) ≤
      1+(2+m^2)*T+(log (1+T)+log R+(2+m^2)*T)*(∫ v in (0:ℝ)..T, V v) := by
  have h : Curve Q P m T := ⟨ht,ha,hn,hp,hd⟩
  refine ⟨h.history_cont hv,fun t he => ⟨h.history_ge hu t he,fun l hl => ?_⟩,
    h.first_integral,h.second_integral,h.weighted_history hv hu hr⟩
  rw [add_sub_cancel_left]
  exact h.lookback hv hu he hl

theorem radius_payment {T m R X C : ℝ} {Q P V : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ Q t) (hr : ∀ t ∈ Icc 0 T, Q t ≤ R)
    (hp : ContinuousOn P (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2+m^2)/2-P t) t)
    (hv : ContinuousOn V (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hx : 1 ≤ X) (hc : 1 ≤ C)
    (h₀ : Q 0 + (2+m^2)*T ≤ C) (hl : log (1+T) + log R + (2+m^2)*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (hs : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108)
    (hi : (∫ s in (0:ℝ)..T, V s) ≤ C*X^144) :
    let H := fun s => 1 + ∫ v in (0:ℝ)..s, V v / ((Q s)⁻¹ + (s-v))
    let N := fun s => 1 + X^162/(Q s)^2 + X^30*H s/(Q s)^2 + X^120/Q s
    ContinuousOn N (Icc 0 T) ∧
    (∀ s ∈ Icc 0 T, 1 ≤ N s ∧ X^162 ≤ N s*Q s^2 ∧
      H s ≤ N s*Q s^2 ∧ X^270*H s ≤ N s^3*Q s^4) ∧
    (∫ s in (0:ℝ)..T, (1 + P s)*(X^135/Q s)) ≤ 2*C*X^189 ∧
    (∫ s in (0:ℝ)..T, (1 + P s)*N s) ≤ (6*C+C^2)*X^174 := by
  have h : Curve Q P m T := ⟨ht,ha,hn,hp,hd⟩
  exact ⟨h.scale_cont hv X,fun s he => scale_bounds hx (ha s he) (h.history_ge hu s he),
    h.rough_cost hx hc h₀ hq,h.improved_cost hv hu hr hx hc h₀ hl hq hs hi⟩

end DeGregorio.StrainTime

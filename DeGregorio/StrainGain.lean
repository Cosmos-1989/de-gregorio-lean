module
public import DeGregorio.RiccatiStatement

/-! # Integrating a scale split, with no dyadic cost -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.StrainTime

theorem gain {A F B D : ℝ → ℝ} {T X K C J : ℝ} (n : ℕ)
    (ht : 0 ≤ T) (hx : 1 ≤ X) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (ia : IntervalIntegrable A volume 0 T) (if' : IntervalIntegrable F volume 0 T)
    (ib : IntervalIntegrable B volume 0 T) (id' : IntervalIntegrable D volume 0 T)
    (hf : (∫ t in (0:ℝ)..T, F t) ≤ C*X^54)
    (hd : (∫ t in (0:ℝ)..T, D t) ≤ C*X^54)
    (hb : (∫ t in (0:ℝ)..T, B t) ≤ J*X^(54+3*n))
    (ha : ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b → A t ≤ K*(F t + B t / b + b^2*D t)) :
    (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+J)*X^(54+2*n) := by
  have hp := zero_lt_one.trans_le hx
  have hn : 0 < X^n := by positivity
  have hi := (ib.div_const (X^n))
  have hj := id'.const_mul ((X^n)^2)
  have he := intervalIntegral.integral_mono_on ht ia (((if'.add hi).add hj).const_mul K)
    (fun t hh => ha t hh _ hn)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (if'.add hi) hj,
    intervalIntegral.integral_add if' hi,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at he
  have hu := hf.trans (scaled_le hx hc (show 54 ≤ 54+2*n from Nat.le_add_right _ _))
  have hv : (∫ t in (0:ℝ)..T, B t) / X^n ≤ J*X^(54+2*n) := by
    rw [div_le_iff₀ hn,mul_assoc,← pow_add,show 54+2*n+n=54+3*n by omega]
    exact hb
  have hw : (X^n)^2*(∫ t in (0:ℝ)..T, D t) ≤ C*X^(54+2*n) := by
    refine (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans_eq ?_
    rw [pow_add X 54 (2*n),Nat.mul_comm 2 n,pow_mul]
    ring
  rw [mul_assoc K]
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith only [hu,hv,hw]) hk)

theorem improved_gain {T m R X C K : ℝ} {Q P V A F D : ℝ → ℝ}
    (h : Curve Q P m T) (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hr : ∀ t ∈ Icc 0 T, Q t ≤ R) (hx : 1 ≤ X) (hc : 1 ≤ C) (hk : 0 ≤ K)
    (ht : Q 0 + overhead m*T ≤ C) (hl : price m T R ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (hp : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108)
    (hu : (∫ s in (0:ℝ)..T, V s) ≤ C*X^144)
    (ia : IntervalIntegrable A volume 0 T) (if' : IntervalIntegrable F volume 0 T)
    (id' : IntervalIntegrable D volume 0 T)
    (hf : (∫ t in (0:ℝ)..T, F t) ≤ C*X^54)
    (hd : (∫ t in (0:ℝ)..T, D t) ≤ C*X^54)
    (ha : ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b → A t ≤
      K*(F t + (1+P t)*inverseScale X Q V t / b + b^2*D t)) :
    (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+(6*C+C^2))*X^134 := by
  have hi : IntervalIntegrable (fun t => (1+P t)*inverseScale X Q V t) volume 0 T :=
    ((continuousOn_const.add h.cont).mul (h.scale_cont hv _)).intervalIntegrable_of_Icc h.time
  exact gain 40 h.time hx hk (zero_le_one.trans hc) ia if' hi id' hf hd
    (h.improved_cost hv hn hr hx hc ht hl hq hp hu) ha

theorem rough_gain {T m X C K : ℝ} {Q P A F D : ℝ → ℝ} (h : Curve Q P m T)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hk : 0 ≤ K) (ht : Q 0 + overhead m*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (ia : IntervalIntegrable A volume 0 T) (if' : IntervalIntegrable F volume 0 T)
    (id' : IntervalIntegrable D volume 0 T)
    (hf : (∫ t in (0:ℝ)..T, F t) ≤ C*X^54)
    (hd : (∫ t in (0:ℝ)..T, D t) ≤ C*X^54)
    (ha : ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b → A t ≤
      K*(F t + (1+P t)*(X^135/Q t) / b + b^2*D t)) :
    (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+2*C)*X^144 := by
  have hi : IntervalIntegrable (fun t => (1+P t)*(X^135/Q t)) volume 0 T :=
    ((continuousOn_const.add h.cont).mul (continuousOn_const.div h.continuous
      (fun _ he => (h.positive _ he).ne'))).intervalIntegrable_of_Icc h.time
  exact gain 45 h.time hx hk (zero_le_one.trans hc) ia if' hi id' hf hd
    (h.rough_cost hx hc ht hq) ha

theorem two_gains {T m R X C K : ℝ} {Q P V A F D : ℝ → ℝ} (ht : 0 ≤ T)
    (ha : ∀ t ∈ Icc 0 T, 1 ≤ Q t) (hr : ∀ t ∈ Icc 0 T, Q t ≤ R)
    (hp : ContinuousOn P (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ P t)
    (he : ∀ t ∈ Icc 0 T, HasDerivAt Q ((Q t^2+m^2)/2-P t) t)
    (hv : ContinuousOn V (Icc 0 T)) (hu : ∀ t ∈ Icc 0 T, 0 ≤ V t)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hk : 0 ≤ K)
    (h₀ : Q 0 + (2+m^2)*T ≤ C) (hl : log (1+T) + log R + (2+m^2)*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, Q s) ≤ C*X^54)
    (hs : (∫ s in (0:ℝ)..T, Q s^2) ≤ C*X^108)
    (ia : IntervalIntegrable A volume 0 T) (if' : IntervalIntegrable F volume 0 T)
    (id' : IntervalIntegrable D volume 0 T)
    (hf : (∫ t in (0:ℝ)..T, F t) ≤ C*X^54)
    (hd : (∫ t in (0:ℝ)..T, D t) ≤ C*X^54) :
    let H := fun s => 1 + ∫ v in (0:ℝ)..s, V v / ((Q s)⁻¹ + (s-v))
    let N := fun s => 1 + X^162/(Q s)^2 + X^30*H s/(Q s)^2 + X^120/Q s
    let split := fun B : ℝ → ℝ => ∀ t ∈ Icc 0 T, ∀ b : ℝ, 0 < b →
      A t ≤ K*(F t + (1+P t)*B t / b + b^2*D t)
    (split (fun t => X^135/Q t) → (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+2*C)*X^144) ∧
    ((∫ s in (0:ℝ)..T, V s) ≤ C*X^144 → split N →
      (∫ t in (0:ℝ)..T, A t) ≤ K*(2*C+(6*C+C^2))*X^134) := by
  have h : Curve Q P m T := ⟨ht,ha,hn,hp,he⟩
  exact ⟨rough_gain h hx hc hk h₀ hq ia if' id' hf hd,fun hb =>
    improved_gain h hv hu hr hx hc hk h₀ hl hq hs hb ia if' id' hf hd⟩

end DeGregorio.StrainTime

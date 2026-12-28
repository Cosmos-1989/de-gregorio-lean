module
public import DeGregorio.MoveWindows

/-! # Two bounds on the cost of discarding bounded values -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


open scoped ContDiff

theorem clipped_estimate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : Fisher.coefficient f c S ≤ K₁)
    {W : ℝ} (hw : 1 ≤ W) :
    let Y := Fisher.level f c K₀ K₁
    let H := fun a b : ℝ => min (max (-a*b) 0) (|a| * W)
    let E := fun r => (∫ x in (0:ℝ)..2*π, H (f x) (f (x+r)) + H (f (x+r)) (f x))/r^3
    IntegrableOn E (Ioc 0 π) ∧ (∫ r in Ioc 0 π, E r) ≤ 64*K₁*Y*W*(1+log Y) := by
  have g : LevelBounds f c S K₀ K₁ := ⟨⟨⟨hf,hp⟩,norm_profile ⟨hf,hp⟩,hc,hs⟩,hk,ht⟩
  intro Y H E
  have he : E = soft W f := by
    funext r
    simp [soft,E,H,hit,clipped]
  rw [he]
  exact soft_bound g le_rfl hw

theorem full_source {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : Fisher.coefficient f c S ≤ K₁)
    (Z A : Finset ℝ) (a W : ℝ) (hw : 1 ≤ W)
    (hz : ∀ z ∈ Z, f z = 0) (ha : ∀ z ∈ A, f z = 0)
    (h₁ : ∀ x ∈ Ioo a (a+2*π), ∀ y ∈ Ioc x (x+π), f x < -W → W < f y →
      ∃ i ∈ Z, i ∈ Ioo x y)
    (h₂ : ∀ i ∈ Z, ∀ x y, i ∈ Ioo x y → y-x ≤ π → 0 < f x * f y →
      W < |f x| → W < |f y| → ∃ j ∈ A, j ∈ Ioo x y) :
    let Y := Fisher.level f c K₀ K₁
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let p := fun x => max (f x) 0
    let n := fun x => max (-f x) 0
    let I := fun z => ∫ v : ℝ × ℝ, -f (z-v.2)*f (z+v.1)/(v.1+v.2)^3 ∂μ
    let D := fun z => ∫ v : ℝ × ℝ, max (f (z-v.2)*f (z+v.1)) 0/(v.1+v.2)^3 ∂μ
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), (n x*p (x+r)-p x*n (x+r))/r^3) ≤
      (∑ z ∈ Z, I z) + (1+(Z.card:ℝ)) *
        (64*K₁*Y*W*(1+log Y) + 2*Fisher.mass f^2 + ∑ z ∈ A, D z) := by
  have g : LevelBounds f c S K₀ K₁ := ⟨⟨⟨hf,hp⟩,norm_profile ⟨hf,hp⟩,hc,hs⟩,hk,ht⟩
  intro Y μ p n I D
  have hh : Selection f id Z A a W := ⟨hz,ha,h₁,h₂⟩
  have hi (z) (h : z ∈ Z) : central f z = I z :=
    (through_integral (opp_int g.data.smooth (hz z h))).2
  have hd (z) (h : z ∈ A) : aligned f z = D z :=
    (through_integral (same_int g.data.smooth (ha z h))).2
  have he := compare g le_rfl hw hh
  unfold price at he
  simp only [id_eq,interaction,signedPair,Flux.pair,Pi.neg_apply,neg_neg,
    Finset.sum_congr rfl hi,Finset.sum_congr rfl hd] at he
  exact he

end DeGregorio.Crossing

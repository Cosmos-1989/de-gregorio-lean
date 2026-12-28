module
public import DeGregorio.PrincipalBudget

/-! # The signed Fisher interaction on pairs of complete principal profiles -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Crossing Mixed


open scoped Classical ContDiff

theorem principal_order (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (Z : Finset ℝ) (hZ : ∀ z, z ∈ Z ↔
      z ∈ retained f E ∧ z ∈ Icc a (a+2*π) ∧ orientation f E z = 1)
    (W : ℝ) (hW : 1 ≤ W) (hw : ∀ x, ¬Crossing.principal f E x → |f x| ≤ W) :
    let g := fun x => if Crossing.principal f E x then f x else 0
    let l := fun ε z => if ε = (1:ℝ) then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun ε z r => if 0 < r ∧ r < l ε z then ε*g (z+ε*r) else 0
    let h := fun x y : ℝ => if x ≤ y then y-x else 2*π+y-x
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let H := fun x y => min (max (-x*y) 0) (|x| * W)
    let P := fun x y : ℝ => max (-x) 0 * max y 0
    (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), (P (f x) (f (x+r))-P (f (x+r)) (f x))/r^3) ≤
      (∫ r in Ioc (0:ℝ) π, (∫ x in (0:ℝ)..2*π,
        H (f x) (f (x+r))+H (f (x+r)) (f x))/r^3) +
      2*(1+∫ x in (0:ℝ)..2*π, |f x|)^2 +
      ∑ i : ↥Z, ∑ j : ↥Z, if h i j < 1 then
        ∫ q : ℝ × ℝ, v (-1) i q.1*v 1 j q.2/(q.1+q.2+h i j)^3 ∂μ else 0 := by
  intro g l v δ μ H P
  have p : Cycle f E a := ⟨⟨⟨hf,hp⟩,hs,he⟩,ha,ho⟩
  have h : Transport f f id := ⟨⟨hf,hp⟩,strictMono_id,Function.surjective_id,fun _ => rfl,
    fun _ => Iff.rfl,fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩
  have hc := p.realize h
  rw [Set.image_id] at hc
  have hh : Arrangement (p.moved h) f E W := by
    refine ⟨hc,endpoint_zero ha.1,hW,fun x => ?_⟩
    by_cases hp' : Crossing.principal f E x
    · rw [rest,core_eq hp',sub_self,abs_zero]; exact zero_le_one.trans hW
    rw [rest,core_off hp',sub_zero]
    exact hw x hp'
  have hi : interaction f = (∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ),
      (P (f x) (f (x+r))-P (f (x+r)) (f x))/r^3) := by
    simp only [interaction,signedPair,Flux.pair,Pi.neg_apply,neg_neg,P,
      mul_comm (max (f _) 0)]
  have ht (r : ℝ) : soft W f r = (∫ x in (0:ℝ)..2*π,
      H (f x) (f (x+r))+H (f (x+r)) (f x))/r^3 := by
    simp only [soft,hit,add_neg_cancel_right,H,clipped]
  rw [← hi,show Z = p.up from Finset.ext fun z => (hZ z).trans p.mark.symm]
  refine hh.rectangles.trans_eq (congrArg₂ (· + ·) (congrArg (· + 2*Fisher.mass f^2)
    (integral_congr_ae (Eventually.of_forall ht))) ?_)
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hd : (p.moved h).gap (-1) i j = δ i j := by
    norm_num [Division.gap,Division.center,directed,δ,Cycle.moved,Cycle.carried]
    split <;> ring
  rw [Division.entry,hd,neg_neg]
  split
  · apply integral_congr_ae
    exact Eventually.of_forall fun q => by rw [tensor,cubic,mul_one_div]; rfl
  rfl

end DeGregorio.Local

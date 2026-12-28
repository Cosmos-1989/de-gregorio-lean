module
public import DeGregorio.ArcAssignment

/-! # Geometry of the off-diagonal comparison on the full circle -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Ray Crossing Gaps


open scoped Classical ContDiff

theorem parallel_rays (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E) (hz : ∀ z ∈ E, f z = 0)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (x y : ℝ) (hx : x ∈ retained f E ∧ x ∈ Icc a (a+2*π) ∧ orientation f E x = 1)
    (hy : y ∈ retained f E ∧ y ∈ Icc a (a+2*π) ∧ orientation f E y = 1)
    (hne : x ≠ y) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (A : Finset ℝ) (hA : ∀ z, z ∈ A ↔ z ∈ E ∧ z ∈ Icc (a-8*π) (a+2*π+8*π)) :
    let g := fun s => if Crossing.principal f E s then f s else 0
    let l := fun z => if ε = 1 then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun z r => if 0 < r ∧ r < l z then ε*g (z+ε*r) else 0
    let d := min |x-y| (2*π-|x-y|)
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let K := fun p : ℝ × ℝ => v x p.1 * v y p.2 / (p.1+p.2+d)^3
    Integrable K μ ∧ (∫ p, K p ∂μ) ≤ 2 * ∑ z ∈ A,
      ∫ p : ℝ × ℝ, max (f (z-p.2)*f (z+p.1)) 0 / (p.1+p.2)^3 ∂μ := by
  intro g l v d μ K
  have c : Cycle f E a := ⟨⟨⟨hf,hp⟩,hs,he⟩,ha,ho⟩
  have h : Transport f f id := ⟨⟨hf,hp⟩,strictMono_id,Function.surjective_id,fun _ => rfl,
    fun _ => Iff.rfl,fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩
  let i : c.Index := ⟨x,c.mark.mpr hx⟩
  let j : c.Index := ⟨y,c.mark.mpr hy⟩
  let D := c.moved h
  have hc := c.guarded h hz
  rw [Set.image_id] at hc
  obtain ⟨P,hP⟩ := Flux.test_of_smooth h.smooth
  have hh := (masked_test c.toPattern hP).1
  have hm (k : c.Index) : Admissible (3/2) (D.ray g ε k) := by
    have ht := hc.fits.compact hε hh k
    apply compact_profile (M:=P) ht.cont two_pi_pos ht.right
    intro r hr
    simpa only [ht.left 0 le_rfl,sub_zero,abs_of_nonneg hr] using ht.lip r 0
  have hd : D.distance i j = d := by
    unfold Division.distance Division.center Mixed.circleDist
    rw [sub_sub_sub_cancel_right]; rfl
  have hK : K = Mixed.tensor (D.ray g ε i) (D.ray g ε j) (Mixed.cubic (D.distance i j)) := by
    funext p
    rw [Mixed.tensor,Mixed.cubic,hd,mul_one_div]
    rfl
  have ht : 0 ≤ D.distance i j := by
    obtain ⟨z,_,heq⟩ := D.closest i j
    exact (abs_nonneg _).trans_eq heq
  rw [hK]
  refine ⟨(Mixed.cubic_kernel ht).integral (hm i) (hm j),?_⟩
  have hv := hc.inverse_cube hh.periodic hε
    (show i ≠ j from fun e => hne (congrArg Subtype.val e)) (hm i) (hm j)
  have heq : c.active = A := Finset.ext (fun z => c.active_mem.trans (hA z).symm)
  rw [heq] at hv
  refine hv.trans_eq (congrArg (2 * ·) (Finset.sum_congr rfl (fun z hm => ?_)))
  exact (through_integral (same_int h.smooth (hz z ((hA z).mp hm).1))).2

end DeGregorio.Local

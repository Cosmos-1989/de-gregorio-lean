module
public import DeGregorio.FisherSum

/-! # Slope summability and the finite part in direct form -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Classical
namespace DeGregorio.Fisher

theorem slope_sums {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {a b : ℝ} (hab : a ≤ b) :
    let Z := {x : ℝ // x ∈ Icc a b ∧ f x = 0}
    Summable (fun x : Z => √|deriv f x.val|) ∧
    Summable (fun x : Z => |deriv f x.val| * (1 + |log (|deriv f x.val|)|)) := by
  intro Z
  have hi : Function.Injective (fun x : Z => x.val) := Subtype.val_injective
  have hs : SmoothDatum f := ⟨hf,hp⟩
  constructor
  · apply ((sqrt_sum hs hab (Subset.refl _)).comp_injective hi).congr
    intro x
    simp [Function.comp,weight,x.property]
  apply ((entropy_sum hs hab (Subset.refl _)).comp_injective hi).congr
  intro x
  simp [Function.comp,entropy,weight,x.property]

theorem two_poles {f : ℝ → ℝ} {B l r : ℝ} (hd : Differentiable ℝ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hv : ∀ x y, |deriv f x-deriv f y| ≤ B*|x-y|)
    (hlr : l < r) (hl : f l = 0) (hr : f r = 0)
    (hi : ∀ x ∈ Ioo l r, f x ≠ 0) :
    let E := fun x => (deriv f x)^2 / |f x| - |deriv f l|/(x-l) - |deriv f r|/(r-x)
    (∀ x ∈ Ioo l r, |E x| ≤ 4*B) ∧ IntervalIntegrable E volume l r ∧
    ∀ (x y : ℝ → ℝ), Tendsto x (𝓝[>] 0) (𝓝 l) → Tendsto y (𝓝[>] 0) (𝓝 r) →
      (∀ᶠ t in 𝓝[>] 0, x t ∈ Ioo l r ∧ y t ∈ Ioo l r) →
      Tendsto (fun t => (∫ v in x t..y t, (deriv f v)^2 / |f v|) +
        |deriv f l| * log (x t-l) + |deriv f r| * log (r-y t)) (𝓝[>] 0)
        (𝓝 ((∫ v in l..r, E v) + (|deriv f l|+|deriv f r|)*log (r-l))) := by
  have a : SignArc f l r := ⟨hlr,hl,hr,hi⟩
  have h : Flux.Profile f B := ⟨hd,hp,hb,hv⟩
  exact ⟨fun _ hx => a.remainder_bound h hx,a.remainder_int h,fun _ _ => a.cut_limit h⟩

theorem family_finite {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (c : ℝ) :
    let A := {z : ℝ × ℝ // z.1 < z.2 ∧ f z.1 = 0 ∧ f z.2 = 0 ∧
      (∀ x ∈ Ioo z.1 z.2, f x ≠ 0) ∧ z.1 ∈ Ico c (c+2*π)}
    Countable A ∧ ∃ F : A → ℝ, Summable (fun z => |F z|) ∧
      ∀ z : A, Tendsto (fun η =>
        (∫ x in (z.val.1+η)..(z.val.2-η), (deriv f x)^2 / |f x|) -
        (|deriv f z.val.1| + |deriv f z.val.2|) * log (1/η)) (𝓝[>] 0) (𝓝 (F z)) := by
  intro A
  let e : A → Arcs f c := fun z => ⟨z.val,
    ⟨z.property.1,z.property.2.1,z.property.2.2.1,z.property.2.2.2.1⟩,z.property.2.2.2.2⟩
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z : Arcs f c => z.val) h)
  have hs : SmoothDatum f := ⟨hf,hp⟩
  have := countable_arcs hp c
  obtain ⟨B,h⟩ := Flux.profile_of_smooth hs
  refine ⟨he.countable,fun z => part f (e z).val.1 (e z).val.2,?_,?_⟩
  · have hsum := (parts_sum hs c).comp_injective he
    exact hsum
  intro z
  have ht := (e z).property.1.fisher_limit h
  exact ht

end DeGregorio.Fisher

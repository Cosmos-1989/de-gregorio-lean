module
public import DeGregorio.CompactDensity

/-!
# The mixed comparison with explicit mass and separation constants
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Scale

theorem mixed_all {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (f g : ι → ℝ → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (2*π)) {R B A τ a T : ℝ}
    (ht : 0 < τ) (hu : τ ≤ 1) (ha : 0 < a) (haT : a ≤ T) :
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let d := fun i j => min |x i-x j| (2*π-|x i-x j|)
    let h := fun i j => if x i ≤ x j then x j-x i else 2*π+x j-x i
    let K := fun r s : ℝ => (log (1+r/s)-r/(r+s))/r^3
    let J := fun b r s => 8/(r+s+b)^3 - 2*(99/100)*(K r (s+b) + K s (r+b))
    let valid := fun (v : ι → ℝ → ℝ) =>
      (∀ i, Continuous (v i) ∧ (∀ r, 0 < r → 0 ≤ v i r) ∧ (∀ r, T < r → v i r = 0) ∧
        (∃ P : ℝ, ∀ r, 0 ≤ r → |v i r| ≤ P*r) ∧
        ∀ r ∈ Ioc 0 T, (∫ t in (0:ℝ)..r, v i t) ≤ min (R*r^2) (B*r*√r)) ∧
      ∀ i j, i ≠ j → (∫ p : ℝ × ℝ, v i p.1 * v j p.2 / (p.1+p.2+d i j)^3 ∂μ) ≤ A
    let D := fun (v : ι → ℝ → ℝ) => ∑ i, (Ray.D (Ray.profile (3/2) (v i))).toReal
    let C := ∑ i, ∑ j, if h i j < 1 then
      ∫ p : ℝ × ℝ, f i p.1 * g j p.2 * J (h i j) p.1 p.2 ∂μ else 0
    let N : ℝ := Fintype.card ι
    valid f → valid g →
    (∀ i, Ray.D (Ray.profile (3/2) (f i)) ≠ ⊤ ∧ Ray.D (Ray.profile (3/2) (g i)) ≠ ⊤) ∧
    (∀ i j, Integrable (fun p : ℝ × ℝ => f i p.1 * g j p.2 * J (h i j) p.1 p.2) μ) ∧
    C ≤ 151/(100*π) * (D f + D g) + 44*N*(N-1) *
      (4/τ^2*A + 2*(4*R^2*τ*a + 3*B^2*√τ*(1+3/2*log (T/a)))) := by
  intro μ d h K J valid D C N hf hg
  have hp := ha.trans_le haT
  have build (v : ι → ℝ → ℝ) (hv : valid v) : Family x v R B A T := by
    have hc : ∀ i, Compact (v i) R B T := hv.1
    refine ⟨fun i => (hc i).bounds hp,fun i => (hc i).profile hp,
      fun i => (hc i).2.2.1,?_⟩
    intro i j hij
    simpa only [Mixed.physical,Mixed.tensor,Mixed.cubic,div_eq_mul_inv,one_mul] using! hv.2 i j hij
  have af := build f hf
  have ag := build g hg
  have he : J = Mixed.mixed (99/100) := by
    funext b r s
    simp only [J,Mixed.mixed,Mixed.cubic,Mixed.offset,Mixed.dual,div_eq_mul_inv,one_mul]
    rfl
  unfold C
  rw [he]
  exact ⟨fun i => ⟨(af.admissible i).finite,(ag.admissible i).finite⟩,fun i j =>
    (Mixed.mixed_kernel _ (Mixed.directed_nonneg (hx i) (hx j))).integral
      (af.admissible i) (ag.admissible j),all_centers af ag hx ht hu ha haT⟩

end DeGregorio.Scale

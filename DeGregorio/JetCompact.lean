module
public import DeGregorio.UniformJets
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # A single limiting filter for all spatial and temporal derivatives -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

/-- Every bounded real sequence converges along the same refinement of atTop. -/
abbrev along : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

theorem along_le : along ≤ atTop := Ultrafilter.of_le _

theorem bounded_limit {a : ℕ → ℝ} {C : ℝ} (h : ∀ n, |a n| ≤ C) :
    Tendsto a along (𝓝 (limUnder along a)) := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hm : Icc (-C) C ∈ l.map a := by
    change a ⁻¹' Icc (-C) C ∈ (l : Filter ℕ)
    exact Eventually.of_forall fun i => abs_le.mp (h i)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map a) hm
  have ht : Tendsto a along (𝓝 x) := hx
  rwa [ht.limUnder_eq]

theorem local_limit {E F : Type*} [MetricSpace E] [MetricSpace F]
    {s : Set E} {a : ℕ → E → F} {b : E → F} {C : ℝ}
    (h : ∀ x ∈ s, Tendsto (fun n => a n x) along (𝓝 (b x)))
    (he : ∀ n, ∀ x ∈ s, ∀ y ∈ s, dist (a n x) (a n y) ≤ C*dist x y) :
    TendstoLocallyUniformlyOn a b along s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hu : ∀ᶠ y in 𝓝[s] x, C*dist x y < ε/3 := by
    have hc : ContinuousWithinAt (fun y => C*dist x y) s x :=
      (continuous_const.mul (continuous_const.dist continuous_id)).continuousWithinAt
    exact hc.eventually (gt_mem_nhds (by simp; linarith))
  refine ⟨{y | y ∈ s ∧ C*dist x y < ε/3},inter_mem self_mem_nhdsWithin hu,?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (h x hx) (ε/3) (by positivity))] with n hn
  intro y hy
  have hb := le_of_tendsto ((h x hx).dist (h y hy.1))
    (Eventually.of_forall (fun j => he j x hx y hy.1))
  rw [dist_comm] at hb hn
  exact (dist_triangle (b y) (b x) (a n y)).trans_lt (by
    linarith only [hb,hn,he n x hx y hy.1,hy.2,dist_triangle (b x) (a n x) (a n y)])

def limit (f : SeqField) : Field := fun t x => limUnder along (fun n => f n t x)

theorem AllJets.value {I : Set ℝ} {f : SeqField} (h : AllJets I f)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    Tendsto (fun n => f n t x) along (𝓝 (limit f t x)) := by
  obtain ⟨_,_,e⟩ := h.bounds
  exact bounded_limit (fun n => e n t ht x)

theorem Regular.periodic {f : SeqField} (h : Regular f) : Periodic (limit f) := by
  intro t x
  unfold limit
  simp_rw [show ∀ n, f n t (x+2*π) = f n t x from fun n => (h n).2 t x]

end DeGregorio.Galerkin

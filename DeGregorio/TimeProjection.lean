module
public import DeGregorio.MixedJets

/-! # Time derivatives of projected sources and normalized velocities -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

variable {I : Set ℝ} {f g : SeqField} {m : ℕ}

def Projected (I : Set ℝ) (f g : SeqField) :=
  ∀ n t, t ∈ I → Projects n 1 (f n t) (g n t)

theorem Projected.D (h : Projected I f g) (hi : IsOpen I)
    (hf : Regular f) (hg : Regular g) : Projected I (D f) (D g) := by
  intro n t ht k
  have d := ((hg n).1.coeff_time k t)
  by_cases hk : k ∈ band n
  · rw [ite_eq_left hk,one_smul]
    apply d.unique
    apply ((hf n).1.coeff_time k t).congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds ht] with s hs
    simpa only [ite_eq_left hk,one_smul] using h n s hs k
  · rw [ite_eq_right hk]
    apply d.unique
    apply (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds ht] with s hs
    simpa only [ite_eq_right hk] using h n s hs k

theorem Projected.T (h : Projected I f g) (hi : IsOpen I)
    (hf : Regular f) (hg : Regular g) (m : ℕ) : Projected I (T m f) (T m g) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.D hi (hf.T m) (hg.T m)

theorem Projected.spatial (h : Projected I f g) (hf : Regular f)
    (hg : Regular g) (hs : Spatial I f) : Spatial I g := by
  apply SpatialMass.sup _ hg
  intro j
  obtain ⟨C,hc,e⟩ := hs.mass hf j
  refine ⟨C,hc,fun n t ht => ?_⟩
  have h₁ := hf.data n t
  have h₂ := hg.data n t
  exact (((h n t ht).jet h₁ h₂ j).contract (by simp) (h₁.jet j).1.continuous
    (h₂.jet j).1.continuous).trans (e n t ht)

structure Coupled (w u : SeqField) : Prop where
  strain : ∀ n t, Hilbert (w n t) (deriv (u n t))
  gauge : ∀ n t, (∫ x in (0:ℝ)..2*π, u n t x) = 0

theorem Coupled.D (h : Coupled f g) (hf : Regular f) (hg : Regular g) : Coupled (D f) (D g) := by
  constructor
  · intro n t
    have e := hilbert_time (hf n).1 (hg n).1.space_smooth t
      (Eventually.of_forall (h.strain n))
    rw [show dt (dx (g n)) t = deriv (dt (g n) t) from funext ((hg n).1.mixed t)] at e
    exact e
  intro n t
  apply ((hg n).1.integral t).unique
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  exact Eventually.of_forall (h.gauge n)

theorem Coupled.T (h : Coupled f g) (hf : Regular f) (hg : Regular g) (m : ℕ) :
    Coupled (T m f) (T m g) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.D (hf.T m) (hg.T m)

theorem Coupled.spatial (h : Coupled f g) (hf : Regular f) (hg : Regular g)
    (hs : Spatial I f) : Spatial I g := by
  have hb : SpatialMass I (X g) := by
    intro j
    obtain ⟨C,hc,e⟩ := hs.mass hf j
    refine ⟨C,hc,fun n t ht => ?_⟩
    have a := hf.data n t
    have b := hg.X.data n t
    exact (hilbert (a.jet j).1.continuous (b.jet j).1.continuous
      (jet_hilbert b a (h.strain n t) j)).trans (e n t ht)
  apply SpatialMass.sup _ hg
  intro j
  cases j with
  | zero =>
    obtain ⟨C,hc,e⟩ := hb 0
    refine ⟨C,hc,fun n t ht => ?_⟩
    rw [iteratedDeriv_zero]
    exact (poincare (hg.data n t) (h.gauge n t)).trans
      (by simpa only [iteratedDeriv_zero] using! e n t ht)
  | succ j =>
    simp only [iteratedDeriv_succ']
    exact hb j

end DeGregorio.Galerkin

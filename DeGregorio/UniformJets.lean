module
public import DeGregorio.TimeProjection

/-! # Dimension-independent estimates for every mixed derivative -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

abbrev nonlinear (w u : SeqField) : SeqField := X u*w-u*X w

def AllJets (I : Set ℝ) (w : SeqField) := ∀ m : ℕ, Mixed I m w

variable {I : Set ℝ} {f g : SeqField} {m : ℕ}

theorem Mixed.nonlinear (a : Mixed I m f) (b : Mixed I m g) :
    Mixed I m (nonlinear f g) := (b.X.mul a).sub (b.mul a.X)

theorem AllJets.reg (a : AllJets I f) : Regular f := (a 0).reg

theorem AllJets.D (a : AllJets I f) : AllJets I (D f) := fun j => (a (j+1)).D
theorem AllJets.X (a : AllJets I f) : AllJets I (X f) := fun j => (a j).X

theorem AllJets.bounds (a : AllJets I f) : Bounds I f :=
  ((a 0).spatial 0 le_rfl).bounds

theorem AllJets.nonlinear (a : AllJets I f) (b : AllJets I g) :
    AllJets I (nonlinear f g) := fun j => (a j).nonlinear (b j)

theorem Coupled.mixed (h : Coupled f g) (hf : Mixed I m f) (hg : Regular g) :
    Mixed I m g :=
  ⟨hg,fun j hj => (h.T hf.reg hg j).spatial (hf.reg.T j) (hg.T j) (hf.spatial j hj)⟩

abbrev domain (B : ℝ) := Ioo (-lifespan B) (lifespan B)

namespace Scheme
variable {w u : SeqField} {B : ℝ} {v : ℝ → ℝ} (h : Scheme w u v B)
include h

theorem coupled : Coupled w u := ⟨fun n => (h n).strain,fun n => (h n).gauge⟩

theorem projected : Projected (domain B) (nonlinear w u) (D w) :=
  fun n t ht => (h n).equation t (abs_lt.mpr ht).le

theorem all_w : AllJets (domain B) w := by
  have b : Spatial (domain B) w := h.spatial_mass.sup h.reg_w
  intro k
  induction k with
  | zero =>
    refine ⟨h.reg_w,fun i hi => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact b
  | succ k ih =>
    have a := ih.nonlinear (h.coupled.mixed ih h.reg_u)
    refine ⟨h.reg_w,fun i hi => ?_⟩
    cases i with
    | zero => exact b
    | succ i =>
      rw [T_succ]
      exact (h.projected.T isOpen_Ioo a.reg h.reg_w.D i).spatial
        (a.reg.T i) (h.reg_w.D.T i) (a.spatial i (by omega))

theorem all_u : AllJets (domain B) u :=
  fun m => h.coupled.mixed (h.all_w m) h.reg_u

end Scheme
end DeGregorio.Galerkin

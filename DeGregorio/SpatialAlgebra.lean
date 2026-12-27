module
public import DeGregorio.UniformSpaceJets

/-! # Uniform bounds for products and spatial derivatives -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

variable {I : Set ℝ} {f g : SeqField} {m : ℕ}

abbrev X (f : SeqField) : SeqField := fun n => dx (f n)
abbrev D (f : SeqField) : SeqField := fun n => dt (f n)

theorem Regular.X (h : Regular f) : Regular (X f) :=
  fun n => ⟨(h n).1.space_smooth,(h n).2.space⟩

theorem Regular.D (h : Regular f) : Regular (D f) :=
  fun n => ⟨(h n).1.time_smooth,(h n).2.time⟩

theorem Regular.mul (a : Regular f) (b : Regular g) : Regular (f*g) :=
  fun n => ⟨ContDiff.mul (a n).1 (b n).1,fun t => ((a n).2 t).mul ((b n).2 t)⟩

theorem Regular.add (a : Regular f) (b : Regular g) : Regular (f+g) :=
  fun n => ⟨ContDiff.add (a n).1 (b n).1,fun t => ((a n).2 t).add ((b n).2 t)⟩

theorem Regular.sub (a : Regular f) (b : Regular g) : Regular (f-g) :=
  fun n => ⟨(a n).1.minus (b n).1,fun t => ((a n).2 t).sub ((b n).2 t)⟩

def Bounds (I : Set ℝ) (f : SeqField) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n t, t ∈ I → ∀ x, |f n t x| ≤ C

theorem Bounds.mul (a : Bounds I f) (b : Bounds I g) : Bounds I (f*g) := by
  obtain ⟨C,hc,ec⟩ := a
  obtain ⟨E,he,ee⟩ := b
  refine ⟨C*E,mul_nonneg hc he,fun n t ht x => ?_⟩
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul (ec n t ht x) (ee n t ht x) (abs_nonneg _) hc

theorem Bounds.add (a : Bounds I f) (b : Bounds I g) : Bounds I (f+g) := by
  obtain ⟨C,hc,ec⟩ := a
  obtain ⟨E,he,ee⟩ := b
  exact ⟨C+E,add_nonneg hc he,fun n t ht x =>
    (abs_add_le _ _).trans (add_le_add (ec n t ht x) (ee n t ht x))⟩

theorem Bounds.sub (a : Bounds I f) (b : Bounds I g) : Bounds I (f-g) := by
  obtain ⟨C,hc,ec⟩ := a
  obtain ⟨E,he,ee⟩ := b
  exact ⟨C+E,add_nonneg hc he,fun n t ht x =>
    (abs_sub _ _).trans (add_le_add (ec n t ht x) (ee n t ht x))⟩

abbrev S (m : ℕ) (f : SeqField) : SeqField := fun n t => iteratedDeriv m (f n t)

@[simp] theorem S_zero (f : SeqField) : S 0 f = f :=
  funext fun _ => funext fun _ => iteratedDeriv_zero

theorem S_add (a : Regular f) (b : Regular g) (m : ℕ) : S m (f+g) = S m f + S m g := by
  funext n t x
  exact iteratedDeriv_add (((a.data n t).1.of_le (by simp)).contDiffAt)
    (((b.data n t).1.of_le (by simp)).contDiffAt)

theorem S_sub (a : Regular f) (b : Regular g) (m : ℕ) : S m (f-g) = S m f - S m g := by
  funext n t x
  exact iteratedDeriv_sub (((a.data n t).1.of_le (by simp)).contDiffAt)
    (((b.data n t).1.of_le (by simp)).contDiffAt)

theorem Spatial.bounds (a : Spatial I f) : Bounds I f := by
  rw [← S_zero f]
  exact a 0

theorem Spatial.X (a : Spatial I f) : Spatial I (X f) := by
  intro j
  simpa only [iteratedDeriv_succ'] using! a (j+1)

theorem S_succ (f : SeqField) (m : ℕ) : S (m+1) f = S m (X f) :=
  funext fun _ => funext fun _ => iteratedDeriv_succ'

theorem X_mul (a : Regular f) (b : Regular g) : X (f*g) = X f*g + f*X g := by
  funext n t x
  exact (((a n).1.space_deriv t x).fun_mul ((b n).1.space_deriv t x)).deriv

theorem Spatial.mul (a : Spatial I f) (b : Spatial I g) (ha : Regular f) (hb : Regular g) :
    Spatial I (f*g) := by
  change ∀ m, Bounds I (S m (f*g))
  intro j
  induction j generalizing f g with
  | zero =>
    rw [S_zero]
    exact a.bounds.mul b.bounds
  | succ j ih =>
    rw [S_succ,X_mul ha hb,S_add (ha.X.mul hb) (ha.mul hb.X)]
    exact (ih a.X b ha.X hb).add (ih a b.X ha hb.X)

end DeGregorio.Galerkin

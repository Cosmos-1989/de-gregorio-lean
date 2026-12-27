module
public import DeGregorio.SpatialAlgebra

/-! # Controlling mixed derivatives by induction on the time order -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

variable {I : Set ℝ} {f g : SeqField} {m : ℕ}

def T (m : ℕ) (f : SeqField) : SeqField := Nat.rec f (fun _ v => D v) m

theorem T_next (m : ℕ) (f : SeqField) : T (m+1) f = D (T m f) := rfl

@[simp] theorem T_zero (f : SeqField) : T 0 f = f := rfl

theorem T_succ (m : ℕ) (f : SeqField) : T (m+1) f = T m (D f) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg D ih

theorem Regular.T (h : Regular f) (m : ℕ) : Regular (T m f) := by
  induction m with
  | zero => exact h
  | succ _ ih => exact ih.D

theorem Regular.S (h : Regular f) (m : ℕ) : Regular (S m f) :=
  fun n => ⟨(h n).1.jet m,fun t => ((h.data n t).jet m).2⟩

theorem T_X (a : Regular f) (m : ℕ) : T m (X f) = X (T m f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [T_next,ih]
    exact funext fun n => funext fun t => funext (((a.T m) n).1.mixed t)

theorem T_add (a : Regular f) (b : Regular g) (m : ℕ) : T m (f+g) = T m f + T m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [T_next,ih]
    funext n t x
    exact ((((a.T m) n).1.time_deriv t x).fun_add (((b.T m) n).1.time_deriv t x)).deriv

theorem T_sub (a : Regular f) (b : Regular g) (m : ℕ) : T m (f-g) = T m f - T m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [T_next,ih]
    funext n t x
    exact ((((a.T m) n).1.time_deriv t x).fun_sub (((b.T m) n).1.time_deriv t x)).deriv

theorem D_mul (a : Regular f) (b : Regular g) : D (f*g) = D f*g + f*D g := by
  funext n t x
  exact (((a n).1.time_deriv t x).fun_mul ((b n).1.time_deriv t x)).deriv

structure Mixed (I : Set ℝ) (m : ℕ) (f : SeqField) : Prop where
  reg : Regular f
  spatial : ∀ i ≤ m, Spatial I (T i f)

theorem Mixed.add (a : Mixed I m f) (b : Mixed I m g) : Mixed I m (f+g) := by
  refine ⟨a.reg.add b.reg,fun i hi => ?_⟩
  rw [T_add a.reg b.reg]
  change ∀ k, Bounds I (S k _)
  intro k
  rw [S_add (a.reg.T i) (b.reg.T i)]
  exact Bounds.add (a.spatial i hi k) (b.spatial i hi k)

theorem Mixed.sub (a : Mixed I m f) (b : Mixed I m g) : Mixed I m (f-g) := by
  refine ⟨a.reg.sub b.reg,fun i hi => ?_⟩
  rw [T_sub a.reg b.reg]
  change ∀ k, Bounds I (S k _)
  intro k
  rw [S_sub (a.reg.T i) (b.reg.T i)]
  exact Bounds.sub (a.spatial i hi k) (b.spatial i hi k)

theorem Mixed.X (a : Mixed I m f) : Mixed I m (X f) := by
  refine ⟨a.reg.X,fun i hi => ?_⟩
  rw [T_X a.reg]
  exact (a.spatial i hi).X

theorem Mixed.lower (a : Mixed I (m+1) f) : Mixed I m f :=
  ⟨a.reg,fun i hi => a.spatial i (by omega)⟩

theorem Mixed.D (a : Mixed I (m+1) f) : Mixed I m (D f) := by
  refine ⟨a.reg.D,fun i hi => ?_⟩
  rw [← T_succ]
  exact a.spatial (i+1) (by omega)

theorem Mixed.mul (a : Mixed I m f) (b : Mixed I m g) : Mixed I m (f*g) := by
  induction m generalizing f g with
  | zero =>
    refine ⟨a.reg.mul b.reg,fun i hi => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact (a.spatial 0 le_rfl).mul (b.spatial 0 le_rfl) a.reg b.reg
  | succ m ih =>
    refine ⟨a.reg.mul b.reg,fun i hi => ?_⟩
    cases i with
    | zero => exact (a.spatial 0 (by omega)).mul (b.spatial 0 (by omega)) a.reg b.reg
    | succ i =>
      rw [T_succ,D_mul a.reg b.reg]
      exact ((ih a.D b.lower).add (ih a.lower b.D)).spatial i (by omega)

end DeGregorio.Galerkin

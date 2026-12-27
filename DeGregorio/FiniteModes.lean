module
public import DeGregorio.SobolevEnergy

/-! # Real synthesis on a symmetric Fourier band -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier

open scoped ContDiff ComplexConjugate

def band (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

abbrev Modes (N : ℕ) := ↥(band N) → ℂ

variable {N : ℕ}

theorem in_band {n : ℤ} : n ∈ band N ↔ - (N:ℤ) ≤ n ∧ n ≤ (N:ℤ) := Finset.mem_Icc

@[simp] theorem neg_mem (N : ℕ) (n : ℤ) : -n ∈ band N ↔ n ∈ band N := by
  rw [in_band, in_band]
  omega

@[simp] theorem zero_mem (N : ℕ) : (0:ℤ) ∈ band N := by rw [in_band]; omega

def sample (N : ℕ) (f : ℝ → ℝ) : Modes N := fun n => coeff f n

def read (a : Modes N) (n : ℤ) : ℂ := if h : n ∈ band N then a ⟨n,h⟩ else 0

def symm (a : Modes N) (n : ℤ) := (read a n + conj (read a (-n)))/2

theorem symm_neg (a : Modes N) (n : ℤ) : symm a (-n) = conj (symm a n) := by
  simp [symm,add_comm, map_ofNat]

theorem symm_out (a : Modes N) {n : ℤ} (h : n ∉ band N) : symm a n = 0 := by
  simp [symm,read,h]

theorem symm_sample (N : ℕ) (f : ℝ → ℝ) (n : ℤ) :
    symm (sample N f) n = if n ∈ band N then coeff f n else 0 := by
  by_cases h : n ∈ band N
  · simp [symm,read,sample,h,conj_coeff]
  · rw [symm_out _ h, ite_eq_right h]

def polynomial (a : Modes N) (x : ℝ) :=
  (∑ n ∈ band N, symm a n * basis n x).re

theorem polynomial_value (a : Modes N) (x : ℝ) :
    (polynomial a x:ℂ) = ∑ n ∈ band N, symm a n*basis n x := by
  refine Complex.conj_eq_iff_re.mp ?_
  rw [map_sum]
  refine Finset.sum_bijective (fun n => -n) (Equiv.neg ℤ).bijective
    (fun n => (neg_mem N n).symm) ?_
  intro n _
  rw [map_mul,symm_neg,basis_neg]

theorem basis_smooth (n : ℤ) : ContDiff ℝ ∞ (basis n) := by
  rw [show basis n = _ from funext (basis_exp n)]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    contDiff_const).cexp

theorem symm_smooth (N : ℕ) (n : ℤ) : ContDiff ℝ ∞ (fun a : Modes N => symm a n) := by
  have h (j : ℤ) : ContDiff ℝ ∞ (fun a : Modes N => read a j) := by
    unfold read
    split
    · exact contDiff_apply ℝ (fun _ => ℂ) _
    · exact contDiff_const
  exact ((h n).add (Complex.conjCLE.contDiff.comp (h (-n)))).div_const _

theorem smooth_polynomial : ContDiff ℝ ∞ (fun b : Modes N × ℝ => polynomial b.1 b.2) := by
  apply Complex.reCLM.contDiff.comp
  exact ContDiff.sum (fun n _ => ((symm_smooth N n).comp contDiff_fst).mul
    ((basis_smooth n).comp contDiff_snd))

theorem data (a : Modes N) : SmoothDatum (polynomial a) := by
  refine ⟨?_,?_⟩
  · apply Complex.reCLM.contDiff.comp
    exact ContDiff.sum (fun n _ => contDiff_const.mul (basis_smooth n))
  intro x
  unfold polynomial basis
  simp only [AddCircle.coe_add_period]

theorem spectrum (a : Modes N) (n : ℤ) : coeff (polynomial a) n = symm a n := by
  apply congrFun (identify (data a) (c:=symm a) _) n
  intro x
  rw [polynomial_value]
  exact hasSum_sum_of_ne_finset_zero fun i hi => by rw [symm_out a hi,zero_mul]

end DeGregorio.Galerkin

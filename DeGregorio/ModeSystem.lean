module
public import DeGregorio.FiniteVelocity
public import DeGregorio.FiniteODE

/-! # The Galerkin vector field and its conjugate symmetry -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier

open scoped ContDiff ComplexConjugate

variable {N : ℕ}

def force (a : Modes N) := rhs (velocity a) (polynomial a)

def system (a : Modes N) := sample N (force a)

theorem mode_formula (a : Modes N) (n : ↥(band N)) :
    system a n = ∑ j ∈ band N,
      (hilbertSymbol j * symm a j * symm a (n-j) -
       factor j * symm a j * (Complex.I * ((n:ℤ)-j : ℤ) * symm a (n-j))) := by
  have hu : SmoothDatum (velocity a) := data _
  have hw := data a
  unfold system sample force
  rw [(rhs_expansion hu hw).coefficients (rhs_smooth hu hw),group,
    tsum_eq_sum (s:=band N)]
  · apply Finset.sum_congr rfl
    intro j _
    simp only [source,times,relation a j,derivative hw,velocity_spectrum,spectrum]
  · intro j hj
    simp only [source,times,relation a j,velocity_spectrum,spectrum,symm_out a hj,
      mul_zero,zero_mul,sub_zero]

theorem smooth_system (N : ℕ) : ContDiff ℝ ∞ (system (N:=N)) := by
  apply contDiff_pi.mpr
  intro n
  simp_rw [mode_formula]
  apply ContDiff.sum
  intro j _
  exact (((contDiff_const.mul (symm_smooth N j)).mul (symm_smooth N (n-j))).sub
    ((contDiff_const.mul (symm_smooth N j)).mul (contDiff_const.mul (symm_smooth N (n-j)))))

/-- Symmetry is propagated for every real scalar cutoff. -/
theorem reality {a : ℝ → Modes N} {e : ℝ → ℝ} {f : ℝ → ℝ}
    (h₀ : a 0 = sample N f)
    (h : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt a (e t • system (a t)) t)
    (n : ℤ) (hn : n ∈ band N) :
    EqOn (fun t => read (a t) (-n)) (fun t => conj (read (a t) n)) (Ioo (-1:ℝ) 1) := by
  have d (j : ℤ) (hj : j ∈ band N) (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun s => read (a s) j) (e t • coeff (force (a t)) j) t := by
    simp only [read,dite_eq_left hj]
    exact hasDerivAt_pi.mp (h t ht) ⟨j,hj⟩
  have d₁ := d (-n) ((neg_mem N n).mpr hn)
  have d₂ (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun s => conj (read (a s) n)) (e t • coeff (force (a t)) (-n)) t := by
    rw [conj_coeff, ← show Complex.conjCLE (e t • coeff (force (a t)) n) =
      e t • conj (coeff (force (a t)) n) from map_smul Complex.conjCLE _ _]
    exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (d n hn t ht)
  refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (d₁ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (d₂ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (d₁ t ht).deriv.trans (d₂ t ht).deriv.symm)
    (x:=0) (by constructor <;> norm_num) ?_
  simp [h₀,read,sample,hn,conj_coeff]

end DeGregorio.Galerkin

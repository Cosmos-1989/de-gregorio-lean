module
public import DeGregorio.HigherEnergy

/-! # All spatial derivatives on the common interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

abbrev SeqField := ℕ → Field

def SpatialMass (I : Set ℝ) (w : SeqField) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n t, t ∈ I → mass (iteratedDeriv j (w n t)) ≤ C

def Spatial (I : Set ℝ) (w : SeqField) : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n t, t ∈ I → ∀ x, |iteratedDeriv j (w n t) x| ≤ C

def Regular (w : SeqField) := ∀ n, Smooth (w n) ∧ Periodic (w n)

theorem Regular.data {w : SeqField} (h : Regular w) (n : ℕ) (t : ℝ) :
    SmoothDatum (w n t) := ⟨(h n).1.space t,(h n).2 t⟩

theorem SpatialMass.sup {I : Set ℝ} {w : SeqField} (h : SpatialMass I w)
    (hw : Regular w) : Spatial I w := by
  intro j
  obtain ⟨C,hc,ec⟩ := h j
  obtain ⟨D,hd,ed⟩ := h (j+1)
  refine ⟨√(16*(C+D)),by positivity,?_⟩
  intro n t ht x
  have e := embed ((hw.data n t).jet j) x
  rw [← iteratedDeriv_succ] at e
  rw [← sqrt_sq_eq_abs,Real.sqrt_le_sqrt_iff (by positivity)]
  linarith only [e,ec n t ht,ed n t ht]

theorem Spatial.mass {I : Set ℝ} {w : SeqField} (h : Spatial I w)
    (hw : Regular w) : SpatialMass I w := by
  intro j
  obtain ⟨C,hc,ec⟩ := h j
  refine ⟨2*π*C^2,by positivity,?_⟩
  intro n t ht
  have e : (∫ _ in (0:ℝ)..2*π, C^2) = 2*π*C^2 := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [← e]
  exact intervalIntegral.integral_mono_on two_pi_pos.le
    ((((hw.data n t).jet j).1.continuous.pow 2).intervalIntegrable _ _)
    intervalIntegrable_const (fun x _ => sq_le_sq.mpr ((ec n t ht x).trans (le_abs_self _)))

def Scheme (w u : SeqField) (f : ℝ → ℝ) (B : ℝ) := ∀ n, Family (w n) (u n) n f B

namespace Scheme
variable {w u : SeqField} {f : ℝ → ℝ} {B : ℝ} (h : Scheme w u f B)
include h

theorem reg_w : Regular w := fun n => ⟨(h n).hw,(h n).pw⟩
theorem reg_u : Regular u := fun n => ⟨(h n).hu,(h n).pu⟩

theorem lower (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ n t, |t| ≤ lifespan B → Lower (w n t) (4+j) C := by
  have hB := (h 0).B_nonneg
  induction j with
  | zero => exact ⟨2*(1+B),by linarith,fun n t ht => (h n).base ht⟩
  | succ j ih =>
    obtain ⟨C,hc,ec⟩ := ih
    obtain ⟨D,hd,ed⟩ := higher_rate (k:=4+j) (by omega) hc
    let A := (1+mass (iteratedDeriv (4+j) f))*exp (D*lifespan B)
    refine ⟨max C A,hc.trans (le_max_left _ _),?_⟩
    intro n t ht i hi
    rcases (show i ≤ 4+j by omega).eq_or_lt with rfl|hlt
    · have h₀ := (h n).initial_jet (4+j)
      have h₁ := propagate ((h n).hw.jet (4+j)) hd (life_pos hB).le
        (fun s hs => by
          rw [(h n).jet_rate (4+j) hs]
          exact ed _ _ ((h n).u_data s) ((h n).w_data s) ((h n).strain s) (ec n s hs)) ht
      exact h₁.trans ((mul_le_mul_of_nonneg_right (add_le_add_right h₀ _)
        (exp_pos _).le).trans (le_max_right _ _))
    · exact (ec n t ht i hlt).trans (le_max_left _ _)

theorem spatial_mass : SpatialMass (Ioo (-lifespan B) (lifespan B)) w := by
  intro j
  obtain ⟨C,hc,ec⟩ := h.lower j
  exact ⟨C,zero_le_one.trans hc,fun n t ht => ec n t (abs_lt.mpr ht).le j (by omega)⟩

end Scheme
end DeGregorio.Galerkin

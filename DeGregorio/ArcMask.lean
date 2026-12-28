module
public import DeGregorio.MarkedArms
public import DeGregorio.BoundaryFlux

/-! # Cutting out whole sign arcs preserves the modulus of continuity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Crossing Flux


open scoped Classical

def core (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) := if principal f E x then f x else 0
def rest (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) := f x - core f E x

variable {f : ℝ → ℝ} {E : Set ℝ} {x y P : ℝ}

theorem core_eq (h : principal f E x) : core f E x = f x := ite_eq_left h
theorem core_off (h : ¬principal f E x) : core f E x = 0 := ite_eq_right h

theorem core_ne (h : core f E x ≠ 0) : principal f E x := by
  by_contra he
  exact h (core_off he)

theorem core_le (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : |core f E x| ≤ |f x| := by
  by_cases h : principal f E x
  · rw [core_eq h]
  rw [core_off h,abs_zero]; exact abs_nonneg _

theorem rest_le (f : ℝ → ℝ) (E : Set ℝ) (x : ℝ) : |rest f E x| ≤ |f x| := by
  rw [rest]
  by_cases h : principal f E x
  · rw [core_eq h,sub_self,abs_zero]; exact abs_nonneg _
  rw [core_off h,sub_zero]

def Modulus (f φ : ℝ → ℝ) : Prop := ∀ x y, |f x-f y| ≤ φ |x-y|

theorem boundary (hx : principal f E x) (hy : ¬principal f E y) :
    ∃ z, f z = 0 ∧ |x-z| ≤ |x-y| ∧ |y-z| ≤ |x-y| := by
  obtain ⟨l,r,ha,hl,hr⟩ := hx
  rcases le_or_gt y l with he|he
  · refine ⟨l,ha.1.left,?_,?_⟩ <;>
      rw [abs_le] <;> constructor <;> linarith only [he,hl,le_abs_self (x-y)]
  have hu : r ≤ y := le_of_not_gt fun h => hy ⟨l,r,ha,he,h⟩
  refine ⟨r,ha.1.right,?_,?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith only [hu,hr,neg_le_abs (x-y)]

theorem masked_modulus {φ : ℝ → ℝ} (hm : Monotone φ) (h : Modulus f φ) (E : Set ℝ) :
    Modulus (core f E) φ ∧ Modulus (rest f E) φ := by
  have single (x y : ℝ) (hx : principal f E x) (hy : ¬principal f E y) :
      |core f E x-core f E y| ≤ φ |x-y| ∧ |rest f E x-rest f E y| ≤ φ |x-y| := by
    obtain ⟨z,hz,h₁,h₂⟩ := boundary hx hy
    have hv := (h x z).trans (hm h₁)
    have hu := (h y z).trans (hm h₂)
    simp only [rest,core_eq hx,core_off hy,hz,sub_zero,sub_self,zero_sub,abs_neg] at *
    exact ⟨hv,hu⟩
  have both (x y : ℝ) :
      |core f E x-core f E y| ≤ φ |x-y| ∧ |rest f E x-rest f E y| ≤ φ |x-y| := by
    have hn : 0 ≤ φ |x-y| := (abs_nonneg _).trans (h x y)
    by_cases hx : principal f E x <;> by_cases hy : principal f E y
    · simp only [rest,core_eq hx,core_eq hy,sub_self,abs_zero]; exact ⟨h x y,hn⟩
    · exact single x y hx hy
    · rw [abs_sub_comm,abs_sub_comm x y,abs_sub_comm (rest _ _ x)]
      exact single y x hy hx
    simp only [rest,core_off hx,core_off hy,sub_zero,abs_zero]; exact ⟨hn,h x y⟩
  exact ⟨fun x y => (both x y).1,fun x y => (both x y).2⟩

theorem lip_continuous (hp : 0 ≤ P) (h : Lip f P) : Continuous f := by
  have hh : LipschitzWith ⟨P,hp⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact h x y
  exact hh.continuous

theorem masked_test (p : Pattern f E) (h : Test f P) :
    Test (core f E) P ∧ Test (rest f E) P := by
  have hh := masked_modulus (φ:=fun r => P*r) (fun _ _ e => mul_le_mul_of_nonneg_left e h.nonneg) (f:=f) h.lip E
  have hc : Function.Periodic (core f E) (2*π) := by
    intro x
    simp only [core,p.repeat_principal,h.periodic x]
  exact ⟨⟨lip_continuous h.nonneg hh.1,hc,h.nonneg,fun x => (core_le ..).trans (h.bound x),hh.1⟩,
    ⟨lip_continuous h.nonneg hh.2,h.periodic.sub hc,h.nonneg,fun x =>
      (rest_le ..).trans (h.bound x),hh.2⟩⟩

end DeGregorio.Local

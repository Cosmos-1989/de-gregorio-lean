module
public import DeGregorio.MaskedHardy
public import DeGregorio.MaskTransport
public import DeGregorio.OrientedMoment

/-! # A zero-free inner interval is wholly retained or wholly removed -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Crossing


variable {f : ℝ → ℝ} {E : Set ℝ} {z B ε a r s : ℝ}

theorem no_zero (hp : Flux.Profile f B) (hz : f 0 = 0)
    (hr : r ∈ Ioo 0 (Hardy.start f B)) : f r ≠ 0 :=
  fun e => hr.2.not_ge (Hardy.start_le hp hz hr.1 e)

theorem same_core (he : direction ε) (hx : ∀ t ∈ Ioo 0 a, oriented ε f z t ≠ 0)
    (hr : r ∈ Ioo 0 a) (hs : s ∈ Ioo 0 a) (hc : principal f E (z+ε*r)) :
    principal f E (z+ε*s) := by
  by_contra hn
  obtain ⟨y,hy,h₁,h₂⟩ := boundary hc hn
  have h₃ : |z+ε*r-(z+ε*s)| = |r-s| := by
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      show |ε| = 1 by rcases he with rfl|rfl <;> norm_num,one_mul]
  rw [h₃,abs_le] at h₁ h₂
  let t := ε*(y-z)
  have ht : t ∈ Ioo 0 a := by
    unfold t
    rcases le_total r s with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂
      rcases he with rfl|rfl <;> constructor <;>
        linarith only [hr.1,hs.2,h₁.1,h₁.2,h₂.1,h₂.2]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂
    rcases he with rfl|rfl <;> constructor <;>
      linarith only [hs.1,hr.2,h₁.1,h₁.2,h₂.1,h₂.2]
  exact hx t ht (by rw [oriented,show z+ε*t=y by
    unfold t; rcases he with rfl|rfl <;> ring,hy,mul_zero])

theorem inner_choice (he : direction ε) (hp : Flux.Profile (oriented ε f z) B)
    (hz : oriented ε f z 0 = 0) (E : Set ℝ) :
    (∀ r ∈ Ioo (0:ℝ) (Hardy.start (oriented ε f z) B), ¬principal f E (z+ε*r)) ∨
    ∀ r ∈ Ioo (0:ℝ) (Hardy.start (oriented ε f z) B), principal f E (z+ε*r) := by
  by_cases h : ∃ s ∈ Ioo (0:ℝ) (Hardy.start (oriented ε f z) B), principal f E (z+ε*s)
  · obtain ⟨s,hs,hh⟩ := h
    exact Or.inr fun _ hr => same_core he (fun _ h => no_zero hp hz h) hs hr hh
  exact Or.inl fun r hr e => h ⟨r,hr,e⟩

end DeGregorio.Local

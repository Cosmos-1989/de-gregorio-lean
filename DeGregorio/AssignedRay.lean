module
public import DeGregorio.InnerChoice
public import DeGregorio.CompactRays
public import DeGregorio.HardyTurns

/-! # Endpoint estimates for both sides of every marked interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher


structure Assignment {ι : Type*} (d : Division ι) (f : ℝ → ℝ) (E : Set ℝ) : Prop where
  pattern : Pattern f E
  roots : ∀ i, f (d.lo i) = 0 ∧ f (d.mid i) = 0 ∧ f (d.hi i) = 0
  fits : d.Fits (core f E)

theorem Cycle.realize {f g Y : ℝ → ℝ} {E : Set ℝ} {a : ℝ} (p : Cycle f E a)
    (h : Transport f g Y) : Assignment (p.moved h) g (Y '' E) :=
  ⟨h.pattern p.toPattern,fun i =>
    ⟨Cycle.marked_zero h (p.leading i).left,Cycle.marked_zero h (p.kept i),
      Cycle.marked_zero h (p.trailing i).right⟩,p.fits h⟩

namespace Assignment
variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {E : Set ℝ} {B ε : ℝ}
    (h : Assignment d f E) (hp : Flux.Profile f B) (he : direction ε)

include h he

theorem outer_zero (i : ι) :
    oriented ε f (d.mid i) (d.length ε i) = 0 := by
  rcases he with rfl|rfl
  · simp [oriented,Division.length,h.roots i]
  norm_num [oriented,Division.length,h.roots i]

omit h he in
theorem ray_abs (i : ι) (r : ℝ) :
    d.ray (core f E) ε i r ≤ |oriented ε f (d.mid i) r| := by
  apply (le_abs_self _).trans
  apply (d.ray_le _ _ _ _).trans
  rw [oriented,oriented,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (core_le ..) (abs_nonneg _)

include hp

theorem assigned (i : ι) :
    Masked (oriented ε f (d.mid i)) (d.ray (core f E) ε i) B (d.length ε i) := by
  have hf := h.pattern.smooth
  have hg := Hardy.profile hf hp he (d.mid i)
  have hz : oriented ε f (d.mid i) 0 = 0 := oriented_zero (h.roots i).2.1
  have hb := h.outer_zero he i
  obtain ⟨P,ht⟩ := Flux.test_of_smooth hf
  have hv := (h.fits.compact he (masked_test h.pattern ht).1 i).cont
  refine ⟨oriented_data he hf _,hg,hz,hb,Ioo_subset_Ioc_self (d.lengths _ _),
    hv,h.fits.nonneg he _,ray_abs _,fun r hr => d.ray_outside (fun e => e.2.not_ge hr),?_⟩
  have hh := Hardy.start_le hg hz (d.lengths ε i).1 hb
  have inside (r : ℝ) (hr : r ∈ Ioo 0 (Hardy.start (oriented ε f (d.mid i)) B)) :
      d.ray (core f E) ε i r = ε*core f E (d.mid i+ε*r) :=
    d.ray_inside ⟨hr.1,hr.2.trans_le hh⟩
  rcases inner_choice he hg hz E with h₀|h₀
  · exact .inl (fun r hr => by rw [inside _ hr,core_off (h₀ _ hr),mul_zero])
  refine .inr fun r hr => ?_
  rw [← abs_of_nonneg (h.fits.nonneg he i r),inside _ hr,core_eq (h₀ _ hr),oriented]

end Assignment
end DeGregorio.Local

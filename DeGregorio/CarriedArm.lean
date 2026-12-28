module
public import DeGregorio.RayPath

/-! # The assigned interval, the mask and the field move together -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Crossing


namespace Cycle

variable {w u X : Field} {ε a T t r : ℝ} {E : Set ℝ}
    (p : Cycle (w 0) E a) (h : RegularFlow w u X T) (he : Moment.direction ε)

include h

theorem core_transport (E : Set ℝ) (x : ℝ) :
    core (w T) (X T '' E) (X T x) = core (w 0) E x * dx X T x := by
  by_cases h₁ : principal (w 0) E x
  · rw [core_eq ((Transport.closed h).primary.mpr h₁),core_eq h₁,h.advect]
  rw [core_off ((Transport.closed h).primary.not.mpr h₁),core_off h₁,zero_mul]

include he

theorem arc_tip (i : p.Index) : ∃ C, Tip (p.arm w X ε i T) C := by
  obtain ⟨B,hb⟩ := Flux.profile_of_smooth h.profile_final
  exact ⟨_,((p.realize (Transport.closed h)).assigned hb he i).asymptotics.1⟩

theorem radius_image (i : p.Index) :
    p.radius (X T) ε i = path ε X i T (p.radius (X 0) ε i) := by
  rcases he with rfl|rfl
  · simp [path,relative,radius,h.final.initial]
  norm_num [path,relative,radius,h.final.initial,← sub_eq_add_neg]

theorem path_increases (z : ℝ) : StrictMono (path ε X z T) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [(path_space h he z r).deriv]
  exact h.jac_pos _

theorem arm_transport (i : p.Index) (r : ℝ) :
    p.arm w X ε i T (path ε X i T r) = p.arm w X ε i 0 r * stretch ε X i T r := by
  have hp := path_increases h he i
  have hz : path ε X i T 0 = 0 := relative_zero _ _
  have hi : 0 < path ε X i T r ↔ 0 < r := by
    simpa only [hz] using (hp.lt_iff_lt (a:=0) (b:=r))
  simp only [arm,p.radius_image h he,hi,hp.lt_iff_lt]
  split
  · rw [oriented,oriented,path,unmoved he,core_transport h,
      show X 0 = id from funext h.final.initial,Set.image_id,id_eq,stretch,mul_assoc]
  rw [zero_mul]

theorem reparam (i : p.Index) :
    Reparam (p.arm w X ε i 0) (p.arm w X ε i T) (path ε X i T) (stretch ε X i T) :=
  ⟨p.arc_tip (h.shrink (left_mem_Icc.mpr h.time)) he i,p.arc_tip h he i,relative_zero _ _,
    path_top h he i,path_space h he i,
    (h.final.smooth.space_smooth.space T).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id)),fun _ => h.jac_pos _,
    p.arm_transport h he i⟩

end Cycle
end DeGregorio.Local

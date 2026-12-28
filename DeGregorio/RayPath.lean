module
public import DeGregorio.RayIncrement
public import DeGregorio.AssignedTime

/-! # Material coordinates on either side of a moving center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


def path (ε : ℝ) (X : Field) (z : ℝ) : Field := fun t => relative ε (X t) z
def stretch (ε : ℝ) (X : Field) (z : ℝ) : Field := fun t r => dx X t (z+ε*r)
def speed (ε : ℝ) (u X : Field) (z : ℝ) : Field := fun t => relative ε (u t) (X t z)

variable {w u X : Field} {ε z T t r : ℝ} (h : RegularFlow w u X T) (he : direction ε)
local notation "φ" => path ε X z
local notation "J" => stretch ε X z
local notation "U" => speed ε u X z

include he

theorem unmoved (Y : ℝ → ℝ) (z r : ℝ) :
    Y z + ε*relative ε Y z r = Y (z+ε*r) := by
  rcases he with rfl|rfl <;> unfold relative <;> ring

include h

theorem path_init (z r : ℝ) : path ε X z 0 r = r := by
  simp only [path,relative,h.final.initial]
  rcases he with rfl|rfl <;> ring

theorem path_top (z : ℝ) : path ε X z T (2*π) = 2*π := by
  rcases he with rfl|rfl
  · simp [path,relative,h.lift]
  have hl := h.lift (z-2*π)
  rw [sub_add_cancel] at hl
  simp only [path,relative,neg_one_mul,← sub_eq_add_neg]
  linarith only [hl]

theorem path_space (z r : ℝ) : HasDerivAt (path ε X z T) (stretch ε X z T r) r := by
  have ht := ((hasDerivAt_id' r).const_mul ε).const_add z
  have hi := (((h.final.smooth.space_deriv T (z+ε*r)).comp r ht).sub_const
    (X T z)).const_mul ε
  exact hi.congr_deriv (by unfold stretch; rcases he with rfl|rfl <;> ring)

theorem speed_smooth (z : ℝ) : SmoothDatum (speed ε u X z T) :=
  relative_data he ⟨h.final.hu.space T,h.final.pu T⟩ _

theorem local_strain (z r : ℝ) :
    deriv (speed ε u X z T) (path ε X z T r) = dx u T (X T (z+ε*r)) := by
  unfold speed path
  rw [relative_deriv he ⟨h.final.hu.space T,h.final.pu T⟩,unmoved he]
  rfl

theorem path_time (z r : ℝ) : HasDerivAt (fun t => path ε X z t r)
    (speed ε u X z T (path ε X z T r)) T := by
  unfold speed path
  rw [relative,unmoved he]
  exact ((h.final.ode_at _).fun_sub (h.final.ode_at z)).const_mul ε

theorem stretch_time (z r : ℝ) : HasDerivAt (fun t => stretch ε X z t r)
    (deriv (speed ε u X z T) (path ε X z T r) * stretch ε X z T r) T := by
  rw [local_strain h he]
  exact (h.final.jacobian _).self_of_nhds

theorem stretch_log (z : ℝ) : HasDerivAt (fun t => log (stretch ε X z t 0))
    (dx u T (X T z)) T := by
  have hi := (stretch_time h he z 0).log (h.jac_pos _).ne'
  rw [local_strain h he,mul_div_cancel_right₀ _ (show stretch ε X z T 0 ≠ 0 from
    (h.jac_pos _).ne'),mul_zero,add_zero] at hi
  exact hi

end DeGregorio.Local

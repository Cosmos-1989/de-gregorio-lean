module
public import DeGregorio.DensityChange
public import DeGregorio.Transfer

/-!
# Bounded kernels for the derivatives of two profiles

Write x and y for logarithms. Each radius divided by the total
separation lies between zero and one. This bounds both derivatives
without any lower bound on the center separation.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Mixed

theorem Controlled.const (c : ℝ) : Controlled (fun _ _ => c) :=
  ⟨measurable_const,|c|,fun _ _ => le_rfl⟩

theorem Controlled.mul {L R : ℝ → ℝ → ℝ} (l : Controlled L) (r : Controlled R) :
    Controlled (fun x y => L x y * R x y) := by
  obtain ⟨A,ha⟩ := l.bound
  obtain ⟨B,hb⟩ := r.bound
  refine ⟨l.meas.mul r.meas,A*B,fun x y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha x y) (hb x y) (abs_nonneg _) ((abs_nonneg _).trans (ha x y))

theorem Controlled.pow {L : ℝ → ℝ → ℝ} (l : Controlled L) (n : ℕ) :
    Controlled (fun x y => L x y ^ n) := by
  obtain ⟨A,ha⟩ := l.bound
  refine ⟨l.meas.pow_const n,A^n,fun x y => ?_⟩
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (ha x y) n

def base (h x y : ℝ) := W (exp x) (exp y) h
def share (h x y : ℝ) := exp x / (exp x + exp y + h)
def center (h x y : ℝ) := 1/2 - share h x y

def comparison (c h x y : ℝ) :=
  8 * base h x y ^ 3 + (9 - 4*c) * base h x y

def stage (c h x y : ℝ) :=
  -((24 * base h x y ^ 2 + (9 - 4*c)) * base h x y * center h y x)

def finalKernel (c h x y : ℝ) := base h x y *
  ((72 * base h x y ^ 2 + (9 - 4*c)) * center h x y * center h y x +
   (24 * base h x y ^ 2 + (9 - 4*c)) * (share h x y * share h y x))

variable {h : ℝ}

theorem base_control (hh : 0 ≤ h) : Controlled (base h) := by
  refine ⟨by unfold Function.uncurry base W; fun_prop,1/2,fun x y => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ base h x y by unfold base W; positivity)]
  exact W_le_half (exp_pos x) (exp_pos y) hh

theorem share_control (hh : 0 ≤ h) : Controlled (share h) := by
  refine ⟨by unfold Function.uncurry share; fun_prop,1,fun x y => ?_⟩
  unfold share
  rw [abs_of_pos (by positivity),div_le_iff₀ (by positivity)]
  linarith [exp_pos y]

theorem center_control (hh : 0 ≤ h) : Controlled (center h) :=
  (Controlled.const (1/2)).sub (share_control hh)

theorem comparison_control (c : ℝ) (hh : 0 ≤ h) : Controlled (comparison c h) :=
  (((base_control hh).pow 3).scale 8).add ((base_control hh).scale (9-4*c))

theorem stage_control (c : ℝ) (hh : 0 ≤ h) : Controlled (stage c h) := by
  have b := base_control hh
  have a := ((((b.pow 2).scale 24).add (Controlled.const (9-4*c))).mul b).mul
    (center_control hh).flip
  unfold stage
  simpa only [neg_one_mul] using a.scale (-1)

theorem final_control (c : ℝ) (hh : 0 ≤ h) : Controlled (finalKernel c h) := by
  have b := base_control hh
  have x := share_control hh
  have u := center_control hh
  have e := Controlled.const (9-4*c)
  exact b.mul ((((((b.pow 2).scale 72).add e).mul u).mul u.flip).add
    ((((b.pow 2).scale 24).add e).mul (x.mul x.flip)))

end DeGregorio.Mixed

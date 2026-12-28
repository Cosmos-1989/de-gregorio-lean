module
public import DeGregorio.CenterSlices
public import DeGregorio.ShellFlow
public import DeGregorio.StrictMoment

/-! # The two signed sources in separation coordinates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Moment Fisher


def central (f : ℝ → ℝ) (z : ℝ) := ∫ r, through opp f z r ∂Ray.ray
def aligned (f : ℝ → ℝ) (z : ℝ) := ∫ r, through same f z r ∂Ray.ray
def work (f u : ℝ → ℝ) (z : ℝ) := 2 * ∫ x, bracket f u z x
def gap := 1/π * (3/4 - 7/(4*π))

variable {f u : ℝ → ℝ} {z r : ℝ}

theorem same_cont : Continuous (Function.uncurry same) :=
  (continuous_fst.mul continuous_snd).max continuous_const

theorem opp_cont : Continuous (Function.uncurry opp) := continuous_fst.neg.mul continuous_snd

theorem same_le (a b : ℝ) : same a b ≤ |a| * |b| := by
  rw [← abs_mul]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem same_nn (f : ℝ → ℝ) (z : ℝ) (hr : 0 ≤ r) : 0 ≤ through same f z r :=
  div_nonneg (intervalIntegral.integral_nonneg (sub_le_self _ hr)
    (fun _ _ => le_max_right _ _)) (pow_nonneg hr _)

theorem aligned_nn (f : ℝ → ℝ) (z : ℝ) : 0 ≤ aligned f z := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact same_nn f z (mem_Ioi.mp hr).le

theorem gap_pos : 0 < gap := by
  unfold gap
  have hp := pi_pos
  apply mul_pos (by positivity)
  rw [sub_pos,div_lt_iff₀ (by positivity)]
  linarith only [pi_gt_three]

theorem central_eq (hf : SmoothDatum f) (hz : f z = 0) :
    central f z = ∫ r in Ioi (0:ℝ), ∫ s in Ioi (0:ℝ),
      oriented 1 f z r * oriented (-1) f z s / (r+s)^3 := by
  rw [central,(through_integral (opp_int hf hz)).2,opp_eq,
    ← Mixed.physical_cubic (ray_admissible hf hz right) (ray_admissible hf hz left)]
  rfl

theorem strict (hf : SmoothDatum f) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (hz : f z = 0) :
    8/π * central f z - 3/4 * work f u z ≤
      -gap*((Moment.energy (oriented 1 f z)).toReal+(Moment.energy (oriented (-1) f z)).toReal) := by
  rw [central_eq hf hz]
  exact strict_identity hf hu hh hz

theorem aligned_eq (hf : SmoothDatum f) (hz : f z = 0) :
    aligned f z = ∫ p, Shell.interaction f z p ∂Ray.quadrant := by
  rw [aligned,(through_integral (same_int hf hz)).2]
  simp only [wedge,same,Shell.interaction,Shell.both,Shell.arm,one_mul,neg_one_mul,
    ← sub_eq_add_neg,mul_comm (f (z-_))]

end DeGregorio.Crossing

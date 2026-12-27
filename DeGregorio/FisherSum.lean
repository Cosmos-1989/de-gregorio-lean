module
public import DeGregorio.ArcFamily

/-! # Absolute convergence of the Fisher finite parts -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
namespace Fisher

def logCost (B : ℝ) := 1 + |log B| + |log (2*π)|

theorem logCost_pos (B : ℝ) : 0 < logCost B := by unfold logCost; positivity

theorem slope_log {d B s : ℝ} (hd : 0 < d) (h : d ≤ 2*π)
    (hb : 0 < B) (hs : 0 ≤ s) (he : s ≤ B*d) :
    s * |log d| ≤ logCost B * entropy s := by
  rcases hs.eq_or_lt with hz|hp
  · subst s; simp [entropy]
  have hi := log_le_log hp he
  rw [log_mul hb.ne' hd.ne'] at hi
  have hh : |log d| ≤ logCost B + |log s| := by
    rw [abs_le,logCost]
    constructor
    · linarith only [hi,neg_le_abs (log s),le_abs_self (log B),abs_nonneg (log (2*π))]
    linarith only [log_le_log hd h,le_abs_self (log (2*π)),abs_nonneg (log B),abs_nonneg (log s)]
  have hv : |log s| ≤ logCost B * |log s| :=
    le_mul_of_one_le_left (abs_nonneg _) (by unfold logCost; rw [add_assoc]; exact le_add_of_nonneg_right (by positivity))
  rw [entropy,mul_left_comm, mul_add (logCost B),mul_one]
  exact mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right hv _)) hs

def information (f : ℝ → ℝ) (c : ℝ) :=
  ∑' z : Arcs f c, part f z.val.1 z.val.2

end Fisher
open Fisher

theorem SignArc.part_bound {f : ℝ → ℝ} {B l r : ℝ} (a : SignArc f l r)
    (h : Flux.Profile f B) :
    |part f l r| ≤ 4*B*(r-l) + logCost B * (entropy |deriv f l| + entropy |deriv f r|) := by
  refine (abs_add_le _ _).trans (add_le_add (a.remainder_integral h) ?_)
  rw [abs_mul,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),add_mul,mul_add]
  have hg := h.gap a.left a.right a.length
  exact add_le_add (slope_log (sub_pos.mpr a.length) (a.size h.periodic) h.pos (abs_nonneg _) hg.2)
    (slope_log (sub_pos.mpr a.length) (a.size h.periodic) h.pos (abs_nonneg _) hg.1)

theorem Fisher.parts_sum {f : ℝ → ℝ} (hf : SmoothDatum f) (c : ℝ) :
    Summable (fun z : Arcs f c => |part f z.val.1 z.val.2|) := by
  obtain ⟨B,h⟩ := Flux.profile_of_smooth hf
  exact Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => z.property.1.part_bound h)
    (((length_sum hf.2 c).mul_left (4*B)).add ((endpoints_sum hf c).mul_left (logCost B)))

end DeGregorio

module
public import DeGregorio.MaskedAction
public import DeGregorio.OmittedData

/-! # Uniform absolute work of all discarded arcs on one assigned profile -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Material Moment Hardy Line


def discardCost (S W : ℝ) := (20480*S+416)*W

theorem discard_nn {S W : ℝ} (hs : 0 ≤ S) (hw : 1 ≤ W) : 0 ≤ discardCost S W := by
  have := zero_le_one.trans hw
  unfold discardCost
  positivity

theorem Masked.discard {v f Q : ℝ → ℝ} {b B Y W S : ℝ}
    (h : Masked f v B b) (hq : Limited Q W Y) (hs : |deriv f 0| ≤ S)
    (hy : (∫ x in (0:ℝ)..b, capped f B x) + 4*S ≤ Y) :
    Absolute (action v Q) (Ioi 0) (discardCost S W * (Y*L Y)) := by
  have hi := h.outer_bound.2.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))).trans hy)
  have ht := (h.near_action hq).join (h.outer_action hq hi)
    (start_nonneg f h.profile.pos) h.start_bound
  have hz (x : ℝ) (hx : b ≤ x) : action v Q x = 0 := by rw [action,h.outside _ hx,zero_mul]
  apply (ht.extend h.size.1.le hz).enlarge
  have hw := zero_lt_one.trans_le hq.cap
  have hp := zero_lt_one.trans_le hq.high
  have hS := (abs_nonneg _).trans hs
  have hh := mul_le_mul hs (level_log hq.high) hp.le hS
  unfold discardCost
  linear_combination (20480*W)*hh

theorem rotated_cap {f : ℝ → ℝ} {B ε b c : ℝ} (hf : SmoothDatum f)
    (hp : Flux.Profile f B) (hc : f c = 0) (he : direction ε) (hb : b ∈ Ioc 0 (2*π)) (z : ℝ) :
    (∫ r in (0:ℝ)..b, capped (oriented ε f z) B r) ≤ budget f B c := by
  rw [Hardy.cap_eq hf he]
  rcases he with rfl|rfl
  · simp only [one_mul]
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact subinterval_budget hf hp hc (le_add_of_nonneg_right hb.1.le) (by rw [add_sub_cancel_left]; exact hb.2)
  simp only [neg_one_mul,← sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_sub_left,sub_zero]
  exact subinterval_budget hf hp hc (sub_le_self _ hb.1.le) (by rw [sub_sub_cancel]; exact hb.2)

namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem discarded_work (he : direction ε) (i : ι) :
    Absolute (action (d.ray g ε i) (transform (oriented ε (rest f E) (d.mid i))))
      (Ioi 0) (discardCost S W * (Y*L Y)) := by
  have ha := h.masked he i
  have hh := h.funds.data
  refine ha.discard (discarded_strain h.assigned.pattern h.funds h.cover h.omitted he _) ?_ ?_
  · rw [oriented_deriv he h.smooth,mul_zero,add_zero]
    exact hh.slopes _ (h.assigned.roots i).2.1
  exact (add_le_add (rotated_cap h.smooth hh.profile hh.root he ha.size _) le_rfl).trans
    h.funds.available

end Slice
end DeGregorio.Local

module
public import DeGregorio.PrincipalPairs

/-! # The ordered interaction with a uniform cost for all omitted arcs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Crossing Material


namespace Arrangement

variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {E : Set ℝ}
    {W ε : ℝ} (h : Arrangement d f E W)
local notation "g" => core f E
include h

variable [Fintype ι]

theorem rectangles :
    interaction f ≤ (∫ r in Ioc (0:ℝ) π, soft W f r) + 2*mass f^2 + d.ordered g := by
  obtain ⟨_,_,_,hk⟩ := h.level_set
  have hs := soft_bound hk le_rfl h.cover
  have ht := trace_middle h.smooth
  have hf := trace_tail h.smooth
  let F := fun (p : ι × ι) => d.projection g p.1 p.2
  have hi (p : ι × ι) (_ : p ∈ Finset.univ) : IntegrableOn (F p) (Ioi 0) :=
    (h.projection_int p.1 p.2).1
  have hn (p : ι × ι) (_ : p ∈ Finset.univ) (r : ℝ) (_ : 0 < r) : 0 ≤ F p r :=
    h.projection_nn _ _ _
  have hb (r : ℝ) (hr : r ∈ Ioc (0:ℝ) π) :
      imbalance f r/r^3 ≤ (soft W f r + Crossing.trace f r) + ∑ p, F p r := by
    rcases le_total r 1 with hh|hh
    · exact (h.short_order ⟨hr.1,hh⟩).trans
        (add_le_add (le_add_of_nonneg_right (trace_nn f r)) le_rfl)
    exact (imbalance_middle h.smooth hh).trans ((le_add_of_nonneg_left
      (soft_nonneg (zero_le_one.trans h.cover) f hr.1.le)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg (fun p hp => hn p hp r hr.1))))
  have he := cover_integral (G:=F) (Z:=Finset.univ) (imbalance_int h.smooth)
    (hs.1.add ht.1) hf.1 hi hn hb (fun _ hr => imbalance_far h.smooth hr)
  rw [interaction_eq h.smooth]
  refine he.trans (add_le_add ?_ ?_)
  · rw [integral_add' hs.1 ht.1]
    linarith only [ht.2,hf.2]
  rw [Fintype.sum_prod_type]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (h.projection_int i j).2)

end Arrangement

theorem ordered_estimate : OrderedEstimate := by
  intro K W hk hw
  have hp := zero_lt_one.trans_le hk
  have hq := zero_lt_one.trans_le hw
  refine ⟨64*K*W+2,by positivity,?_⟩
  intro ι _ d f u E G c S K₀ r C A V h
  have hd : Arrangement d f E W := ⟨h.assigned,h.seam,h.cover,h.omitted⟩
  have hs := (soft_bound h.funds le_rfl h.cover).2
  have hl := mul_le_mul_of_nonneg_left h.allow (show 0 ≤ 64*K*W by positivity)
  unfold overhead at hs
  linarith only [hd.rectangles,hs,hl,h.allow_mass]

end DeGregorio.Local

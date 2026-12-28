module
public import DeGregorio.PairProjection
public import DeGregorio.TraceMass

/-! # Bounding the dangerous order by one full rectangle for each short directed gap -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher Crossing


namespace Arrangement

variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {E : Set ℝ}
    {W ε : ℝ} (h : Arrangement d f E W)
local notation "g" => core f E
include h

theorem large_core {x : ℝ} (hx : W < |f x|) : g x = f x := by
  by_cases hp : principal f E x
  · exact core_eq hp
  have hw := h.omitted x
  rw [rest,core_off hp,sub_zero] at hw
  exact (hx.not_ge hw).elim

variable [Fintype ι]

theorem residue_cover {r x : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    (hx : x ∈ Ioo d.start (d.start+2*π)) :
    residue W (f x) (f (x+r)) ≤
      ∑ p : ι × ι, d.orderedStrip g p.1 p.2 r x := by
  have hn (p : ι × ι) (_ : p ∈ Finset.univ) := h.strip_nn p.1 p.2 r x
  rcases le_or_gt (residue W (f x) (f (x+r))) 0 with hh|hh
  · exact hh.trans (Finset.sum_nonneg hn)
  have hp := zero_le_one.trans h.cover
  obtain ⟨hb,hl,hu⟩ := residue_pos hp hh
  have ht := h.large_core ((show W < -f x by linarith only [hl]).trans_le (neg_le_abs _))
  have hs := h.large_core (hu.trans_le (le_abs_self _))
  have hz : g d.start = 0 := abs_eq_zero.mp (le_antisymm
    ((core_le ..).trans_eq (by rw [h.seam,abs_zero])) (abs_nonneg _))
  have ha : g x < 0 := ht.trans_lt (hl.trans_le (neg_nonpos.mpr hp))
  have hc : 0 < g (x+r) := (hp.trans_lt hu).trans_eq hs.symm
  obtain ⟨i,j,he⟩ := h.assigned.fits.forward h.period hz hx hr ha hc
  refine hb.trans (le_trans ?_ (Finset.single_le_sum
    (f:=fun p : ι × ι => d.orderedStrip g p.1 p.2 r x) hn (Finset.mem_univ (i,j))))
  dsimp only
  rw [he,← ht,← hs,against,max_eq_left (mul_nonneg (neg_nonneg.mpr ha.le) hc.le)]

theorem short_order {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    imbalance f r/r^3 ≤ soft W f r + ∑ p : ι × ι, d.projection g p.1 p.2 r := by
  have hf := h.smooth
  have hc : Continuous (fun x => residue W (f x) (f (x+r))) := by
    have := hf.1.continuous
    unfold residue Crossing.up clipped
    fun_prop
  have hi (p : ι × ι) (_ : p ∈ Finset.univ) :=
    (h.strip_cont p.1 p.2 r).intervalIntegrable (μ:=volume) d.start (d.start+2*π)
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo
    (le_add_of_nonneg_right (a:=d.start) two_pi_pos.le)
    (hc.intervalIntegrable _ _) (IntervalIntegrable.sum _ hi)
    (fun _ hx => by simpa only [Finset.sum_apply] using h.residue_cover hr hx)
  simp only [Finset.sum_apply] at hh
  rw [intervalIntegral.integral_finsetSum hi] at hh
  have hm := div_le_div_of_nonneg_right hh (pow_nonneg hr.1.le 3)
  rw [residue_eq hf,Finset.sum_div] at hm
  have he := hm.trans (Finset.sum_le_sum (fun p _ => h.project_strip p.1 p.2 hr.1))
  rw [imbalance,sub_div]
  linarith only [he,div_nonneg (Flux.mass_nonneg f r) (pow_nonneg hr.1.le 3)]

end Arrangement
end DeGregorio.Local

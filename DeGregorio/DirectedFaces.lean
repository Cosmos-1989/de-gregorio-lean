module
public import DeGregorio.ShiftedSlices

/-! # The lift of a negative point followed by a positive point -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed


namespace Division
variable {ι : Type*} {d : Division ι} {g : ℝ → ℝ} {x y r : ℝ}
    (h : d.Fits g)

theorem gap_direct {i j : ι} (hij : d.mid i ≤ d.mid j) :
    d.gap (-1) i j = d.mid j - d.mid i := by
  norm_num [gap,center,directed,hij]

theorem gap_wrap {i j : ι} (hij : d.mid j < d.mid i) :
    d.gap (-1) i j = d.mid j + 2*π - d.mid i := by
  norm_num [gap,center,directed,hij.not_ge]
  ring

include h

theorem Fits.down_ray (hx : x ∈ Ioo d.start (d.start+2*π)) (hn : g x < 0) :
    ∃ i, x ∈ Ioo (d.lo i) (d.mid i) ∧ d.ray g (-1) i (d.mid i-x) = -g x := by
  obtain ⟨i,hi⟩ := h.2.2.2 x hx hn.ne
  have hl : x < d.mid i := by
    rcases lt_trichotomy x (d.mid i) with he|he|he
    · exact he
    · rw [he,(h.1 i).2.1] at hn
      exact (lt_irrefl _ hn).elim
    exact (hn.not_ge (h.2.2.1 i _ ⟨he,hi.2⟩)).elim
  refine ⟨i,⟨hi.1,hl⟩,?_⟩
  have ht : d.mid i-x ∈ Ioo 0 (d.length (-1) i) := by
    norm_num [length,sub_pos,hl,hi.1]
  rw [d.ray_inside ht,oriented,neg_one_mul,neg_one_mul,← sub_eq_add_neg,sub_sub_cancel]

theorem Fits.up_ray (hy : y ∈ Ioo d.start (d.start+2*π)) (hp : 0 < g y) :
    ∃ j, y ∈ Ioo (d.mid j) (d.hi j) ∧ d.ray g 1 j (y-d.mid j) = g y := by
  obtain ⟨j,hj⟩ := h.2.2.2 y hy hp.ne'
  have hl : d.mid j < y := by
    rcases lt_trichotomy (d.mid j) y with he|he|he
    · exact he
    · rw [← he,(h.1 j).2.1] at hp
      exact (lt_irrefl _ hp).elim
    exact (hp.not_ge (h.2.1 j _ ⟨hj.1,he⟩)).elim
  refine ⟨j,⟨hl,hj.2⟩,?_⟩
  have ht : y-d.mid j ∈ Ioo 0 (d.length 1 j) := by simp [length,sub_pos,hl,hj.2]
  rw [d.ray_inside ht,oriented,one_mul,one_mul,add_sub_cancel]

def orderedStrip (d : Division ι) (g : ℝ → ℝ) (i j : ι) (r x : ℝ) :=
  if d.gap (-1) i j < 1 then
    stripProduct (d.ray g (-1) i) (d.ray g 1 j) (r-d.gap (-1) i j) (d.mid i-x)
  else 0

theorem Fits.forward (hp : Function.Periodic g (2*π)) (hz : g d.start = 0)
    (hx : x ∈ Ioo d.start (d.start+2*π)) (hr : r ∈ Ioc (0:ℝ) 1)
    (hn : g x < 0) (hy : 0 < g (x+r)) :
    ∃ i j, d.orderedStrip g i j r x = -g x*g (x+r) := by
  obtain ⟨i,hi,hv⟩ := h.down_ray hx hn
  rcases lt_trichotomy (x+r) (d.start+2*π) with hl|hl|hl
  · obtain ⟨j,hj,hu⟩ := h.up_ray ⟨hx.1.trans (lt_add_of_pos_right _ hr.1),hl⟩ hy
    have hm : d.mid i ≤ d.mid j := by
      by_contra! he
      linarith only [d.order he,hj.2,hi.1,hr.1]
    have hh : d.gap (-1) i j < 1 := by
      rw [gap_direct hm]
      linarith only [hi.2,hj.1,hr.2]
    refine ⟨i,j,?_⟩
    rw [orderedStrip,ite_eq_left hh,stripProduct,hv,gap_direct hm,
      show r-(d.mid j-d.mid i)-(d.mid i-x)=x+r-d.mid j by ring,hu]
  · rw [hl,hp,hz] at hy
    exact (lt_irrefl _ hy).elim
  have ht : x+r-2*π ∈ Ioo d.start (d.start+2*π) := by
    constructor <;> linarith only [hl,hx.2,hr.2,pi_gt_three]
  obtain ⟨j,hj,hu⟩ := h.up_ray ht (by rwa [hp.sub_eq])
  have hm : d.mid j < d.mid i := by linarith only [hi.2,hj.1,hr.2,pi_gt_three]
  have hh : d.gap (-1) i j < 1 := by
    rw [gap_wrap hm]
    linarith only [hi.2,hj.1,hr.2]
  refine ⟨i,j,?_⟩
  rw [orderedStrip,ite_eq_left hh,stripProduct,hv,gap_wrap hm,
    show r-(d.mid j+2*π-d.mid i)-(d.mid i-x)=x+r-2*π-d.mid j by ring,hu,hp.sub_eq]

end Division
end DeGregorio.Local

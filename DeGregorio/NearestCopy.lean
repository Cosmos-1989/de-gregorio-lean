module
public import DeGregorio.Separation
public import DeGregorio.ScaleFamily

/-! # Lifting a pair of parallel rays across the period cut -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Mixed


namespace Division
variable {ι : Type*} {f g : ℝ → ℝ} {x y r s ε L : ℝ} {i j : ι} (d : Division ι)

def Copy (j : ι) (y : ℝ) := y = d.mid j ∨ y = d.mid j + 2*π ∨ y = d.mid j - 2*π

def distance (i j : ι) := circleDist π (d.center i) (d.center j)

theorem closest (i j : ι) : ∃ y, d.Copy j y ∧ |d.mid i-y| = d.distance i j := by
  have hi := d.range i
  have hj := d.range j
  rw [distance,center,center,circleDist,sub_sub_sub_cancel_right]
  rcases le_total |d.mid i-d.mid j| (2*π-|d.mid i-d.mid j|) with h|h
  · exact ⟨_,.inl rfl,(min_eq_left h).symm⟩
  rw [min_eq_right h]
  rcases le_total (d.mid j) (d.mid i) with he|he
  · refine ⟨_,.inr (.inl rfl),?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonpos (by linarith only [hi.2,hj.1] : d.mid i-(d.mid j+2*π) ≤ 0)]
    ring
  refine ⟨_,.inr (.inr rfl),?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr he),
    abs_of_nonneg (by linarith only [hi.1,hj.2] : 0 ≤ d.mid i-(d.mid j-2*π))]
  ring

theorem copy_value (hp : Function.Periodic f (2*π)) (hc : d.Copy j y)
    (hs : d.ray f ε j s ≠ 0) :
    ε*f (place y ε s) = d.ray f ε j s := by
  rw [d.sample hs]
  rcases hc with rfl|rfl|rfl
  · rfl
  · rw [place,add_right_comm,hp]; rfl
  rw [place,show d.mid j-2*π+ε*s=d.mid j+ε*s-2*π by ring,hp.sub_eq]; rfl

theorem copy_outside (hne : i ≠ j) (he : direction ε) (hc : d.Copy j y)
    (hs : d.ray f ε j s ≠ 0) : place y ε s ∉ d.face ε i := by
  have hh := d.point he hs
  have hv := d.interior hh
  intro ht
  have hu := d.interior ht
  rcases hc with rfl|rfl|rfl
  · exact hne (d.unique (d.enclosed ht) (d.enclosed hh))
  · unfold place at hu hv
    linarith only [hv.1,hu.2]
  unfold place at hu hv
  linarith only [hv.2,hu.1]

theorem copy_near (i : ι) (he : direction ε) (hc : d.Copy j y)
    (hs : d.ray f ε j s ≠ 0) : |place y ε s-d.mid i| ≤ 8*π := by
  have hh := d.interior (d.point he hs)
  have hi := d.range i
  rcases hc with rfl|rfl|rfl <;> unfold place at * <;>
    rw [abs_le] <;> constructor <;> linarith only [hh.1,hh.2,hi.1,hi.2,pi_pos]

theorem place_distance (he : direction ε) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |place x ε r-place y ε s| ≤ r+s+|x-y| := by
  have hu : |ε| = 1 := by rcases he with rfl|rfl <;> norm_num
  rw [place,place,show x+ε*r-(y+ε*s)=ε*(r-s)+(x-y) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,hu,one_mul]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hr,abs_of_nonneg hs])

end Division
end DeGregorio.Local

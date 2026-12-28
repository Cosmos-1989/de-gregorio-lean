module
public import DeGregorio.CrossingSheet
public import DeGregorio.TerminalCycle

/-! # A fixed finite family of crossing kernels controls distinct intervals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Crossing


def majorant2 (g Y : ℝ → ℝ) (A : Finset ℝ) (p : ℝ × ℝ) := ∑ i ∈ A, sheet g (Y i) p

theorem majorant_nn (g Y : ℝ → ℝ) (A : Finset ℝ) (p : ℝ × ℝ) : 0 ≤ majorant2 g Y A p :=
  Finset.sum_nonneg fun _ _ => sheet_nn ..

theorem majorant_int {g Y : ℝ → ℝ} {A : Finset ℝ} (hg : SmoothDatum g)
    (hz : ∀ i ∈ A, g (Y i) = 0) :
    Integrable (majorant2 g Y A) plane ∧
      (∫ p, majorant2 g Y A p ∂plane) = 2*∑ i ∈ A, aligned g (Y i) := by
  have hi i hi := (sheet_int hg (hz i hi)).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold majorant2
  rw [integral_finsetSum _ hi,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ he => (sheet_int hg (hz _ he)).2)

namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Cycle f E a)


def region (a : ℝ) := Icc (a-8*π) (a+2*π+8*π)

def active : Finset ℝ := (p.sparse (a-8*π) (a+2*π+8*π)).toFinset

theorem active_mem : x ∈ p.active ↔ x ∈ E ∧ x ∈ region a := Finite.mem_toFinset _

theorem active_kind : ∀ i ∈ p.active, i ∈ E := fun _ hi => (p.active_mem.mp hi).1

variable {g Y : ℝ → ℝ} (h : Transport f g Y)

include h p

omit p in
theorem region_iff : Y x ∈ region (Y a) ↔ x ∈ region a := by
  have he z : Y (z+8*π) = Y z+8*π := by
    rw [show z+8*π=z+2*π+2*π+2*π+2*π by ring,h.lift,h.lift,h.lift,h.lift]; ring
  have ho := he (a-8*π)
  rw [sub_add_cancel] at ho
  rw [region,region,show Y a-8*π=Y (a-8*π) by linarith only [ho],
    ← h.lift,← he,mem_Icc,mem_Icc,h.inc.le_iff_le,h.inc.le_iff_le]

theorem across (hx : x ∈ region a) (hy : y ∈ region a)
    (hz : z ∈ retained f E) (hi : z ∈ Ioo x y)
    (hp : 0 < core g (Y '' E) (Y x) * core g (Y '' E) (Y y)) :
    ∃ i ∈ p.active, Y i ∈ Ioo (Y x) (Y y) := by
  obtain ⟨⟨l,r,hl,hs⟩,h₁⟩ := h.core_sign (left_ne_zero_of_mul hp.ne')
  obtain ⟨⟨v,w,hv,ht⟩,h₂⟩ := h.core_sign (right_ne_zero_of_mul hp.ne')
  obtain ⟨i,he,hu,hv⟩ := separated p.smooth p.sparse hl hv hs ht
    (h₁.trans ((sign_eq hp).trans h₂.symm)) hz hi
  exact ⟨i,p.active_mem.mpr ⟨he,hx.1.trans hu.le,hv.le.trans hy.2⟩,h.inc hu,h.inc hv⟩

theorem distinct {z : ℝ} (hx : x ∈ region (Y a)) (hy : y ∈ region (Y a))
    (hz : z ∈ retained f E) (hi : Y z ∈ Ioo x y ∨ Y z ∈ Ioo y x)
    (hp : 0 < core g (Y '' E) x * core g (Y '' E) y) :
    core g (Y '' E) x * core g (Y '' E) y / |x-y|^3 ≤ majorant2 g Y p.active (x,y) := by
  obtain ⟨v,rfl⟩ := h.onto x
  obtain ⟨w,rfl⟩ := h.onto y
  have hv := (region_iff h).mp hx
  have hw := (region_iff h).mp hy
  have hh : ∃ i ∈ p.active, Y i ∈ Ioo (Y v) (Y w) ∨ Y i ∈ Ioo (Y w) (Y v) := by
    rcases hi with hi|hi
    · obtain ⟨i,he,hs⟩ := p.across h hv hw hz (h.inside.mp hi) hp
      exact ⟨i,he,.inl hs⟩
    obtain ⟨i,he,hs⟩ := p.across h hw hv hz (h.inside.mp hi) (by rwa [mul_comm])
    exact ⟨i,he,.inr hs⟩
  obtain ⟨i,he,hh⟩ := hh
  rw [core_eq (core_ne (left_ne_zero_of_mul hp.ne')),core_eq (core_ne (right_ne_zero_of_mul hp.ne'))]
  exact (div_le_div_of_nonneg_right (le_max_left _ 0) (by positivity)).trans
    ((straddled hh g).trans (Finset.single_le_sum (f:=fun j => sheet g (Y j) (Y v,Y w))
      (fun j _ => sheet_nn ..) he))

end Cycle
end DeGregorio.Local

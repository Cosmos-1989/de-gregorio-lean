module
public import DeGregorio.MixedRows
public import DeGregorio.RootPayments

/-! # The local slope flux and the cost of summing the boundary terms -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher


def bulkWork (v U : ℝ → ℝ) := 2*π * ∫ r in (0:ℝ)..2*π, work v U r

namespace Division

variable {ι : Type*} (d : Division ι) (g : ℝ → ℝ) {ε : ℝ}

def workAt (u : ℝ → ℝ) (ε : ℝ) (i : ι) :=
  bulkWork (d.ray g ε i) (relative ε u (d.mid i))

end Division

namespace Assignment
variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ}
    {ε B S c Y Z : ℝ} (h : Assignment d f E) (k : Control f B c S)
    (hu : SmoothDatum u) (hq : ∀ x, f x = 0 → |deriv u x| ≤ 48*Y)
include h k hu hq

theorem flux (he : direction ε) (i : ι) :
    d.workAt (core f E) u ε i ≤
      π*rate (d.ray (core f E) ε i) (relative ε u (d.mid i)) + π*(S*(48*Y)) := by
  obtain ⟨_,hs,ht⟩ := (h.assigned k.profile he i).asymptotics
  have hz := (h.roots i).2.1
  rw [oriented_deriv he k.smooth,mul_zero,add_zero] at ht
  have he' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hq _ hz)) hs
  have hh := mul_le_mul_of_nonneg_right (ht.trans (k.slopes _ hz))
    ((abs_nonneg _).trans (hq _ hz))
  have hv := mul_le_mul_of_nonneg_left (he'.trans hh) pi_pos.le
  rw [Division.workAt,bulkWork,rate,relative_deriv he hu,mul_zero,add_zero]
  linarith only [hv]

theorem sum_flux [Fintype ι] (hw : ∀ ε, direction ε → ∀ i,
    d.reward (core f E) ε i ≤ d.workAt (core f E) u ε i + Z) :
    d.both (core f E) ≤ π*d.localRate (core f E) u +
      Fintype.card ι * (2*(Z+π*(S*(48*Y)))) := by
  have hi := fun ε he i => (hw ε he i).trans
    (add_le_add (h.flux k hu hq he i) (le_refl Z))
  unfold Division.both Division.localRate
  rw [Finset.mul_sum,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by linarith only [hi _ left i,hi _ right i]

end Assignment
end DeGregorio.Local

module
public import DeGregorio.DisjointCaps
public import DeGregorio.FisherLevel

/-! # The localized moment costs at most one Fisher finite part -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Moment


variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {E : Set ℝ} {B c S K₀ K₁ : ℝ}

def Division.sumAt [Fintype ι] (d : Division ι) (g : ℝ → ℝ) :=
  ∑ i, (moment (d.ray g (-1) i) + moment (d.ray g 1 i))

def price (K S : ℝ) (n : ℕ) := K + n*(28*S)

namespace Assignment
variable (h : Assignment d f E) (g : Control f B c S)
include h g

theorem half_cost {ε : ℝ} (he : direction ε) (i : ι) :
    moment (d.ray (core f E) ε i) ≤
    (∫ r in (0:ℝ)..d.length ε i, capped (oriented ε f (d.mid i)) B r) + 14*S := by
  have ht := (h.assigned g.profile he i).bound
  rw [oriented_deriv he g.smooth,mul_zero,add_zero] at ht
  exact ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (g.slopes _ (h.roots i).2.1) (by norm_num)))

theorem pair_cost (i : ι) :
    moment (d.ray (core f E) (-1) i) + moment (d.ray (core f E) 1 i) ≤
      (∫ x in d.lo i..d.hi i, capped f B x) + 28*S := by
  rw [← d.cap_pair g.smooth g.profile.pos.le]
  linarith only [h.half_cost g left i,h.half_cost g right i]

theorem sum_cost [Fintype ι] :
    d.sumAt (core f E) ≤ budget f B c + Fintype.card ι * (28*S) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h.pair_cost g i)
  conv_rhs at he => rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact he.trans (add_le_add (d.cap_budget g.smooth g.profile g.root) le_rfl)

omit g in
theorem unique_cost [Fintype ι] (k : LevelBounds f c S K₀ K₁) :
    d.sumAt (core f E) ≤ information f c + price K₁ S (Fintype.card ι)*log (K₀+norm3 f) := by
  have hl := log_norm3 k.base f
  have hm := k.lower
  have he := mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) k.data.S_nonneg))
  unfold level at hm
  unfold price
  linarith only [hm,hl,k.data.S_nonneg,he,h.sum_cost k.data]

end Assignment
end DeGregorio.Local

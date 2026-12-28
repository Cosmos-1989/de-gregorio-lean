module
public import DeGregorio.AssignedFlux

/-! # The corrected derivative after summing the ordered pairs and source terms -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Material Fisher


def allowance (Y R A V : ℝ) := Y*L Y + Closure.error R A V

theorem level_log {Y : ℝ} (hh : 1 ≤ Y) : Y ≤ Y*L Y :=
  le_mul_of_one_le_right (zero_le_one.trans hh) (Closure.one_log hh)

namespace Family
variable {ι : Type*} {d : Division ι} {g : ℝ → ℝ} {G : ℝ × ℝ → ℝ}
  {r C A V Y : ℝ} (h : Family d g G r C A V)
include h

theorem le_error : A ≤ Closure.error r A V :=
  (le_mul_of_one_le_left (zero_le_one.trans h.cost) (Closure.coarse_one h.high)).trans
    (Closure.error_le_left h.high h.signal A)

theorem log_le (Y : ℝ) : Y*L Y ≤ allowance Y r A V :=
  le_add_of_nonneg_right (zero_le_one.trans (h.cost.trans h.le_error))

omit h in
theorem err_le (hy : 1 ≤ Y) : Closure.error r A V ≤ allowance Y r A V :=
  le_add_of_nonneg_left (zero_le_one.trans (hy.trans (level_log hy)))

theorem level_le (hy : 1 ≤ Y) : Y ≤ allowance Y r A V :=
  (level_log hy).trans (h.log_le _)

theorem admissible (ε : ℝ) (he : Moment.direction ε) (i : ι) :
    Ray.Admissible (3/2) (d.ray g ε i) := (h.compact ε he i).profile (by positivity)

theorem savings [Fintype ι] [DecidableEq ι] (hy : 1 ≤ Y) :
    8*d.ordered g - 99/100*d.both g ≤
      multiplicity (Fintype.card ι)*fee C * allowance Y r A V := by
  rw [← d.excess_eq g h.admissible]
  exact h.absorbed.trans (mul_le_mul_of_nonneg_left (err_le hy)
    (mul_nonneg (multiplicity_nn _) (fee_nn _)))

end Family

def totalCost (n : ℕ) (C S M P Q : ℝ) :=
  (multiplicity n*fee C+8*P+2*π*(48*M) + 99/100*n*(2*(Q+π*(S*48))))/π

theorem totalCost_nn (n : ℕ) (C : ℝ) {S M P Q : ℝ}
    (hs : 0 ≤ S) (hm : 0 ≤ M) (hp : 0 ≤ P) (hq : 0 ≤ Q) : 0 ≤ totalCost n C S M P Q := by
  have hf := fee_nn C
  have hn := multiplicity_nn n
  unfold totalCost
  positivity

theorem spatial_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {d : Division ι}
    {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ} {c S M B Y r C A V P Q : ℝ}
    (h : Assignment d f E) (k : Control f B c S) (hu : SmoothDatum u)
    (hh : Hilbert f (deriv u)) (hy : 1 ≤ Y)
    (hq : ∀ x, f x = 0 → |deriv u x| ≤ 48*Y)
    (hr : rootSum f c (deriv u) ≤ M*(48*Y)) (hm : 0 ≤ M)
    (g : Family d (core f E) G r C A V)
    (hp : interaction f ≤ d.ordered (core f E) + P*allowance Y r A V)
    (hw : ∀ ε, Moment.direction ε → ∀ i, d.reward (core f E) ε i ≤
      d.workAt (core f E) u ε i + Q*allowance Y r A V) :
    d.drift f (core f E) u c ≤ totalCost (Fintype.card ι) C S M P Q * allowance Y r A V := by
  have he := g.level_le hy
  have hj := h.sum_flux k hu hq hw
  have hl := mul_le_mul_of_nonneg_left he (mul_nonneg k.S_nonneg (by norm_num : (0:ℝ) ≤ 48))
  have hn := mul_le_mul_of_nonneg_left hl (mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) pi_pos.le)
  have hd := hr.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by norm_num)) hm)
  rw [Division.drift,signed_rate k.smooth hu.derivative hh,totalCost,div_mul_eq_mul_div _ _ (allowance Y r A V),
    le_div_iff₀ pi_pos]
  have hπ : 8/π*interaction f*π = 8*interaction f := by field_simp
  linarith only [g.savings hy,hj,hn,mul_le_mul_of_nonneg_right hd pi_pos.le,hπ,hp]

end DeGregorio.Local

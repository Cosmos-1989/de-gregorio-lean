module
public import DeGregorio.RayVariation
public import DeGregorio.FisherDerivative

/-! # The derivative of the corrected Fisher functional on every regular prefix -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


variable {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {a c t T : ℝ} {w u X : Field} {E : Set ℝ}

def Division.localRate (d : Division ι) (g u : ℝ → ℝ) :=
  ∑ i, (rate (d.ray g (-1) i) (relative (-1) u (d.mid i)) +
    rate (d.ray g 1 i) (relative 1 u (d.mid i)))

def Division.drift (d : Division ι) (f g u : ℝ → ℝ) (c : ℝ) :=
  Fisher.rate f (deriv u) c - 99/100 * d.localRate g u

namespace Cycle
variable (p : Cycle f E a)

def changeRate (w u X : Field) (c t : ℝ) :=
  Fisher.rate (w t) (dx u t) (X t c) - 99/100 *
    ∑ i : p.Index, (rate (p.arm w X (-1) i t) (speed (-1) u X i t) +
      rate (p.arm w X 1 i t) (speed 1 u X i t))

def functional (w X : Field) (c : ℝ) :=
  Closure.corrected (Closure.info w X c) (p.localMoment w X)

theorem drift_eq (h : Transport f (w t) (X t)) :
    p.changeRate w u X c t =
      (p.moved h).drift (w t) (core (w t) (X t '' E)) (u t) (X t c) := rfl

variable (h : RegularFlow w u X T) (hi : w 0 = f)
include h hi

theorem corrected_cont (c : ℝ) : ContinuousOn (p.changeRate w u X c) (Icc 0 T) := by
  subst f
  apply ContinuousOn.sub (h.rate_cont c)
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  exact fun i _ => (p.rate_cont h Moment.left i).add (p.rate_cont h Moment.right i)

theorem corrected_rate (hc : w 0 c = 0) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (p.functional w X c) (p.changeRate w u X c t) (Icc 0 T) t := by
  subst f
  refine (h.fisher_derivWithin hc ht).fun_sub ((HasDerivWithinAt.fun_sum ?_).const_mul _)
  intro i _
  exact (p.moment_rate h Moment.left i ht).fun_add (p.moment_rate h Moment.right i ht)

omit h hi

theorem prefix_rates (q : Segment w u X T) (hi : w 0 = f) (hc : w 0 c = 0) :
    IntervalIntegrable (p.changeRate w u X c) volume 0 T ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (p.functional w X c) (p.changeRate w u X c t) (Icc 0 T) t := by
  have he : q.W 0 = f := q.w₀.trans hi
  have hh : q.W 0 c = 0 := by rw [q.w₀,hc]
  have hd : EqOn (p.changeRate w u X c) (p.changeRate q.W q.U q.Y c) (Icc 0 T) := by
    intro s hs
    have hw (ε : ℝ) (i : p.Index) : p.arm w X ε i s = p.arm q.W q.Y ε i s := by
      funext r
      rw [arm,arm,q.hw s hs,q.hx s hs]
    simp only [changeRate,speed,dx,hw,q.hw s hs,q.hu s hs,q.hx s hs]
  have hf : EqOn (p.functional w X c) (p.functional q.W q.Y c) (Icc 0 T) := by
    intro s hs
    rw [functional,functional,Closure.corrected,Closure.corrected,Closure.info,Closure.info,
      p.segment_eq q hs,q.hw s hs,q.hx s hs]
  refine ⟨((p.corrected_cont q.regular he c).congr hd).intervalIntegrable_of_Icc q.regular.time,?_⟩
  intro t ht
  rw [hd ht]
  exact (p.corrected_rate q.regular he hh ht).congr hf (hf ht)

end Cycle
end DeGregorio.Local

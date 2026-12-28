module
public import DeGregorio.UniqueBound
public import DeGregorio.MixedFlow

/-! # The same labels and the same correction on all regular prefixes -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Moment Material Crossing


namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Cycle f E a)


def radius (Y : ℝ → ℝ) (ε : ℝ) (i : p.Index) :=
  if ε = 1 then Y (p.right i) - Y i else Y i - Y (p.left i)

def arm (w X : Field) (ε : ℝ) (i : p.Index) (s : ℝ) (r : ℝ) :=
  if 0 < r ∧ r < p.radius (X s) ε i then
    oriented ε (core (w s) (X s '' E)) (X s i) r else 0

def localMoment (w X : Field) (s : ℝ) := ∑ i : p.Index,
  (moment (p.arm w X (-1) i s) + moment (p.arm w X 1 i s))

variable {w u X : Field} {T t : ℝ}

theorem arm_eq (h : Transport f (w t) (X t)) (ε : ℝ) (i : p.Index) :
    p.arm w X ε i t = (p.moved h).ray (core (w t) (X t '' E)) ε i := rfl

theorem slice_eq (h : Transport f (w t) (X t)) :
    p.localMoment w X t = (p.moved h).sumAt (core (w t) (X t '' E)) := rfl

theorem segment_eq (q : Segment w u X T) :
    EqOn (p.localMoment w X) (p.localMoment q.W q.Y) (Icc 0 T) := by
  intro s hs
  unfold localMoment
  have he (ε : ℝ) (i : p.Index) : p.arm w X ε i s = p.arm q.W q.Y ε i s := by
    funext r
    rw [arm,arm,q.hw s hs,q.hx s hs]
  simp only [he]

end Cycle

variable {w u X : Field} {T c K₀ K₁ a t r : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "J" => exceptional w X T
local notation "R" => scaleAt w X c K₀ K₁
variable (p : Cycle (w 0) (exceptional w X T) a) {V : ℝ → ℝ}

include b

theorem unique_bound (ht : t ∈ Ico 0 T) :
    p.localMoment w X t ≤ Closure.info w X c t +
      price K₁ (supNorm (deriv (w 0))) (Fintype.card p.Index) * log (K₀+norm3 (w t)) :=
  (p.realize (time_frame b ht)).unique_cost (b.level_at ht)

theorem price_ge (n : ℕ) : 0 ≤ price K₁ (supNorm (deriv (w 0))) n :=
  add_nonneg (zero_le_one.trans (k_one (b.level_at (left_mem_Ico.mpr b.before.pos))))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sup_nonneg b.datum.derivative)))

theorem excludes (h : Critical w u X T)
    (hg : Closure.Across R T (fun r s => Closure.error r (Closure.combined w X p.active s) (V s)))
    (he : Closure.DifferentialBound R T
      (fun r s => Closure.error r (Closure.combined w X p.active s) (V s))
      (Closure.corrected (Closure.info w X c) (p.localMoment w X))) : False :=
  h.no_saving b (Closure.localized b (price_ge b _) (fun _ => unique_bound b p)
    (Closure.gain b hg he))

end DeGregorio.Local

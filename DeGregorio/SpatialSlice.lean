module
public import DeGregorio.SpatialBudget

/-! # Single-time hypotheses for the ordered interaction and the source estimates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher Material


structure Slice {ι : Type*} (d : Division ι) (f u : ℝ → ℝ) (E : Set ℝ) (G : ℝ × ℝ → ℝ)
    (c S K₀ K₁ W R C A V : ℝ) : Prop where
  assigned : Assignment d f E
  seam : f d.start = 0
  velo : SmoothDatum u
  strain : Hilbert f (deriv u)
  funds : LevelBounds f c S K₀ K₁
  cover : 1 ≤ W
  omitted : ∀ x, |rest f E x| ≤ W
  large : level f c K₀ K₁ ≤ R
  high : 1 ≤ C
  masses : ∀ i, Boost.MassBound f (d.mid i) (C*L R*√V)
  signal : level f c K₀ K₁ ≤ V
  cost : mass f^2 ≤ A
  sep : d.Separation (core f E) G (2*A)

namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem smooth : SmoothDatum f := h.funds.data.smooth
theorem one : 1 ≤ R := h.funds.one.trans h.large
theorem visible : 1 ≤ V := h.funds.one.trans h.signal
theorem paid : 1 ≤ A := (one_le_pow₀ (mass_ge _)).trans h.cost

theorem prices (x : ℝ) (hz : f x = 0) : |deriv u x| ≤ 48*Y :=
  (h.funds.data.strain_zero h.velo.derivative.1.continuous h.velo.derivative.2 h.strain hz).trans
    (mul_le_mul_of_nonneg_left h.funds.available (by norm_num))

theorem compact (i : ι) (he : direction ε) {v : ℝ → ℝ}
    (hv : Continuous v) (hn : ∀ r, 0 < r → 0 ≤ v r)
    (hz : ∀ r, 8*π < r → v r = 0) (hd : ∀ r, |v r| ≤ |oriented ε f (d.mid i) r|) :
    Scale.Compact v R (4*C*L R*√V) (8*π) := by
  have hp := zero_lt_one.trans_le h.high
  have hl := zero_lt_one.trans_le (Closure.one_log h.one)
  have hb (x : ℝ) : |f x| ≤ |x-d.mid i| * R :=
    (h.funds.data.linear (h.assigned.roots i).2.1 x).1.trans
      (mul_le_mul_of_nonneg_left (h.funds.available.trans h.large) (abs_nonneg _))
  rw [show 4*C*L R*√V = 4*(C*L R*√V) by ring]
  exact radial h.smooth (h.masses i) (by positivity) he hb (zero_le_one.trans h.one) hv hn hz hd

theorem masked (he : direction ε) (i : ι) :
    Masked (oriented ε f (d.mid i)) (d.ray g ε i) (curvature f) (d.length ε i) :=
  h.assigned.assigned h.funds.data.profile he i

theorem family : Family d g G R C A V := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth h.smooth
  refine ⟨h.sep,(masked_test h.assigned.pattern ht).1.periodic,h.one,h.paid,
    zero_le_one.trans h.visible,fun ε he i => ?_⟩
  have ha := h.masked he i
  exact h.compact i he ha.cont (fun r _ => ha.positive r)
    (fun r hr => ha.outside r (ha.size.2.trans (by linarith only [hr,pi_pos])))
    (fun r => by rw [abs_of_nonneg (ha.positive r)]; exact ha.upper r)

theorem allow : Y*L Y ≤ Z := h.family.log_le Y
theorem allow_err : Closure.error R A V ≤ Z := Family.err_le h.funds.one
theorem allow_cost : A ≤ Z := h.family.le_error.trans h.allow_err
theorem allow_mass : mass f^2 ≤ Z := h.cost.trans h.allow_cost
theorem allow_one : 1 ≤ Z := h.paid.trans h.allow_cost

end Slice
end DeGregorio.Local

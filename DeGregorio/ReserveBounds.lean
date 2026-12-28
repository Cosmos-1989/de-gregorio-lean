module
public import DeGregorio.EnergyReserve

/-! # The selected reserve pays for the whole retained energy -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


structure Prepared (w u X : Field) (V : ℕ → Field) (T z U R A K : ℝ)
    (p : Plan (w 0) U) : Prop where
  insert : Insertion w u X T z R A K
  stage : Stage w u X T U R
  series : Series V w u X T z A
  high : p.threshold ≤ R
  small : 4096*p.B*A ≤ 1

def damping (K : ℝ) := 2000*(200000*K)^2

variable {w u X : Field} {V : ℕ → Field} {T z U R A K t : ℝ}
  {p : Plan (w 0) U}

def forcing (w u : Field) {U : ℝ} (p : Plan (w 0) U) (K R t : ℝ) :=
  damping K + fee p.P p.S*(p.H*size R) + cost w u t/2

namespace Prepared
variable (h : Prepared w u X V T z U R A K p)
include h

theorem available (ht : t ∈ Icc 0 T) (x : ℝ) :
    |w t x| ≤ R*|x-X t z| :=
  (h.insert.spread.funds _ ht).linear
    (((h.stage.flow.shrink ht).zero_iff _).mpr h.insert.gap.zero) x

theorem retained (ht : t ∈ Icc 0 T) (n : ℕ) :
    ordered (V n t) (fineCut R) ≤ adjusted (V n) w u X p.B R (radius A n) t := by
  have hr := h.insert.spread.level
  have hi := h.stage.shrink ht
  have hT := hi.short.1.trans (Flat.horizon_bounds _).2.1
  have hp := radius_pos h.insert.gap.pos n
  have hb := p.profile.pos
  have hs := (mul_le_mul_of_nonneg_left (fine_le hr) (by positivity : 0 ≤ 32*p.B)).trans
    (cutoff_lip hr ((le_max_right ..).trans h.high))
  have hv := h.insert.gap.retain hi.flow (by linarith only [hT]) (fine_ok hr)
    hp (radius_le h.insert.gap.pos.le _) h.insert.fine (h.series.carry n t ht)
    p.profile hs (fun x hx => hi.modulus x (slope_positive hx).2.1)
  unfold adjusted lost
  linarith only [hv,reserve_nonneg hb.le h.insert.spread.R_pos.le hp.le]

theorem nonneg (ht : t ∈ Icc 0 T) (n : ℕ) :
    0 ≤ adjusted (V n) w u X p.B R (radius A n) t := by
  obtain ⟨_,hv⟩ := profile_of_smooth (h.series.carry n t ht).final
  exact (ordered_pos hv (fine_ok h.insert.spread.level).pos).trans (h.retained ht n)

theorem jump (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) (hn : currentIndex X z R A t ≤ n) :
    adjusted (V (n+1)) w u X p.B R (radius A (n+1)) t ≤
      adjusted (V n) w u X p.B R (radius A n) t := by
  have hm := (h.insert.at_index h.series ht hn).toNeedle
  have hh := (h.insert.at_index h.series ht (hn.trans (Nat.le_succ _))).toNeedle
  rw [show radius A n = 2*radius A (n+1) by rw [radius_half]; ring] at hm ⊢
  exact compensated_jump p.profile hm hh (by linarith only [h.insert.spread.level]) (h.available ht)

theorem forcing_nonneg (ht : t ∈ Icc 0 T) : 0 ≤ forcing w u p K R t := by
  have hh := zero_lt_one.trans_le p.H_one
  have hf := fee_pos p.pay.constant p.slope_one
  have hs := zero_lt_one.trans_le (size_one (by linarith only [h.insert.spread.level] : 1 ≤ R))
  have hc := zero_lt_one.trans_le (cost_bounds h.stage.flow ht).2
  unfold forcing damping
  positivity

end Prepared
end DeGregorio.Material

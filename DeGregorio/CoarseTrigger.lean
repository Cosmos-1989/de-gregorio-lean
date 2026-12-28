module
public import DeGregorio.CoarseDistortion
public import DeGregorio.DyadicRadius

/-! # The initial and physical cutoffs for the expanding core -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

variable {w u X : Field} {T z C R a : ℝ}

def L (R : ℝ) := 1 + log R
def trial (C R q : ℝ) := q / (C*R*L R^2)

/-- Constants are uniform in the final time and the chosen level. -/
structure Scale (C R a : ℝ) : Prop where
  big : 1024 ≤ R
  small : 65536 ≤ C
  seed : 0 < a

namespace Scale
variable (k : Scale C R a)
include k

theorem level : 0 < R := by linarith [k.big]
theorem constant : 0 < C := by linarith [k.small]
theorem log_one : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg (by linarith [k.big]))
theorem log_pos : 0 < L R := zero_lt_one.trans_le k.log_one

theorem trial_pos {q : ℝ} (hq : 1 ≤ q) : 0 < trial C R q :=
  div_pos (zero_lt_one.trans_le hq) (mul_pos (mul_pos k.constant k.level) (pow_pos k.log_pos _))

theorem trial_le {q : ℝ} (hq : q ≤ 48*R) : trial C R q ≤ 1/L R^2 ∧
    trial C R q ≤ 1/16 := by
  have hr := k.level
  have hc := k.constant
  have hl := k.log_pos
  have he := mul_le_mul_of_nonneg_right k.small hr.le
  have hu : q ≤ C*R := by linarith only [hr,he,hq]
  unfold trial
  constructor
  · field_simp
    exact hu
  rw [div_le_iff₀ (by positivity)]
  linarith only [hr,hq,he,le_mul_of_one_le_right (mul_pos hc hr).le (one_le_pow₀ k.log_one (n:=2))]

theorem price {q : ℝ} (hq : 1 ≤ q) :
    65536*R*(1+log R)*trial C R q ≤ q := by
  have hr := k.level
  have hc := k.constant
  have hl := k.log_pos
  have hp := zero_lt_one.trans_le hq
  change 65536*R*L R*(q/(C*R*L R^2)) ≤ q
  field_simp
  linarith only [k.small,le_mul_of_one_le_right hc.le k.log_one]

theorem seed_le {q J p : ℝ} (hq : 1 ≤ q) (hj : 0 < J)
    (h₀ : 2*p^2 ≤ a*C) (he : q^2 ≤ 2*p^2*J) :
    trial C R q ≤ J * (a/R) := by
  have hr := k.level
  have hc := k.constant
  have hl := k.log_pos
  have ha := k.seed
  unfold trial
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₀ hj.le,he,
    le_mul_of_one_le_right (zero_le_one.trans hq) hq,
    le_mul_of_one_le_right (show 0 ≤ a*C*J by positivity) (one_le_pow₀ k.log_one (n:=2))]

end Scale

theorem lower (e : Expansion w u X T z) (k : Scale C R a)
    (m : Modulus u X T z R) (hq : dx u T (X T z) ≤ 48*R) (h₀ : 2*dx u 0 z ^2 ≤ a*C) :
    let J := dx X T z
    let b := width X z (a/R) (1/L R^2) T
    Fits X T z (1/L R^2) b ∧ trial C R (dx u T (X T z)) ≤ 64*J*b := by
  let J := dx X T z
  let d := trial C R (dx u T (X T z))
  have hj : 0 < J := e.flow.jac_pos z
  have hd : 0 < d := k.trial_pos e.strain
  have hr : 0 < d/J := by positivity
  have ha : 0 < a/R := div_pos k.seed k.level
  have he : J*(d/J) = d := by field_simp
  have hv := k.trial_le hq
  have hb := e.coarse m k.big hr.le he.le hv.2 (k.price e.strain)
  have hf : Fits X T z (1/L R^2) (d/J/32) := by
    refine ⟨?_,?_⟩
    · rwa [show 32*(d/J/32) = d/J by ring]
    change J * _ ≤ _
    have hu : d ≤ 1/L R^2 := hv.1
    linarith only [hd,he,hu]
  have hle : d/J ≤ a/R := (div_le_iff₀ hj).mpr
    ((k.seed_le e.strain hj h₀ e.quadratic).trans_eq (mul_comm _ _))
  refine ⟨select e.flow ha (by positivity) hf,?_⟩
  have hw := width_lower e.flow ha hf (by linarith only [hr,hle])
  have hh := mul_le_mul_of_nonneg_left hw hj.le
  change d ≤ 64*J*_
  linarith only [he,hh]

end DeGregorio.Material

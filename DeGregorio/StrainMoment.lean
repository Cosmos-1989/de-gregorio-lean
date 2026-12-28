module
public import DeGregorio.StrainInterpolation
public import DeGregorio.StrainPayment

/-! # The expanding strain has an integrable seven-halves moment -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


namespace Seed
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)

variable {v : Field} (a : Witness w X v z R T (d.price R)
    (Seed.gamma (f:=w 0) (z:=z)) d.bill (d.strip X R))

def rate {f : ℝ → ℝ} {p : Plan f U} (s : Seed p z) :=
  multiplier (gamma (f:=f) (z:=z))*s.outer^3*(p.limit+s.bill)

theorem rate_pos {f : ℝ → ℝ} {p : Plan f U} (s : Seed p z) : 0 < s.rate := by
  have ha := mult_large (gamma (f:=f) (z:=z))
  unfold rate
  exact mul_pos (mul_pos (by linarith only [ha])
    (pow_pos (zero_lt_one.trans_le s.outer_one) _)) (by linarith only [s.bill_one,p.large])

include h e hr a

theorem moment :
    (∫ t in (0:ℝ)..T, √(along X (dx u) z t ^ 7)) ≤ d.rate*L R^12*base R^189 := by
  have hh := p.bounds h (d.range hr).1
  have hc := (StrainTime.from_flow h.flow d.zero e.expands.active).continuous
  have hp := (d.scale hr).level
  have hl := (d.scale hr).log_pos
  have hu : 1 ≤ R := by linarith only [e.level]
  let γ := gamma (f:=w 0) (z:=z)
  let A := multiplier γ * d.price R^3 * R
  have hk := d.outer_one.trans (d.price_one hr)
  have ha : 0 ≤ A := by
    have h₁ : 0 < multiplier γ := by linarith only [mult_large γ]
    have h₂ := zero_lt_one.trans_le hk
    unfold A
    positivity
  have he (t) (ht : t ∈ Icc 0 T) :
      √(along X (dx u) z t ^ 7) ≤ A*(energy w t+draw v t) := by
    refine moment_density hu hk (slope_pos (f:=w 0) (z:=z)) (Fisher.mass_ge (w t))
      ENNReal.toReal_nonneg ?_ (e.expands.active t ht) (h.upper t ht z d.zero)
      (d.seventh h e hr a ht)
    unfold energy draw
    linarith only [show 0 ≤ (Ray.dissipation (w t)).toReal from ENNReal.toReal_nonneg]
  have ht := h.flow.time
  have hi := intervalIntegral.integral_mono_on ht
    ((hc.pow 7).sqrt.intervalIntegrable_of_Icc ht) ((hh.2.1.add a.integrable).const_mul A) he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hh.2.1 a.integrable] at hi
  apply (hi.trans (mul_le_mul_of_nonneg_left (add_le_add hh.2.2 a.total) ha)).trans_eq
  rw [size_eq hu]
  unfold A
  rw [show multiplier γ * d.price R ^ 3 * R =
    multiplier γ * d.price R ^ 3 * base R^135 by rw [base_eq hu]]
  unfold rate price γ
  ring

omit a in
theorem moments :
    (∫ t in (0:ℝ)..T, √(along X (dx u) z t ^ 7)) ≤ d.rate*L R^12*base R^189 ∧
    (∫ t in (0:ℝ)..T, along X (dx u) z t) ≤ (1+d.rate*L R^12)*base R^54 ∧
    (∫ t in (0:ℝ)..T, along X (dx u) z t ^ 2) ≤ (1+d.rate*L R^12)*base R^108 := by
  obtain ⟨v,hv⟩ := d.witness h e hr
  have hi := d.moment h e hr hv
  exact ⟨hi,moment_interpolation h.flow.time (by linarith only [e.expands.brief])
    (base_one (by linarith only [e.level])) (StrainTime.from_flow h.flow d.zero
      e.expands.active).continuous e.expands.active hi⟩

end Seed
end DeGregorio.Material

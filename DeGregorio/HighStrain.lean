module
public import DeGregorio.Passage

/-!
# Energy control above the strain threshold

While the strain is positive, the quantity (q²+w²+m²)/J decreases.
It controls |w₀| |w| without a time change. After the first low value
of the strain, a scalar comparison controls the remaining growth.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
open Flow Flat

def high (u X : Field) (x T k : ℝ) : Prop := ∀ t ∈ Icc 0 T, k ≤ dx u t (X t x)

namespace Flow

def particleEnergy (w u X : Field) (x t : ℝ) :=
  (dx u t (X t x) ^ 2 + w t (X t x) ^ 2 + Fourier.mean (w 0) ^ 2) / dx X t x

theorem top_energy {m j q w P : ℝ} (hj : j ≠ 0) :
    ((2*q*((q^2-w^2+m^2)/2-P) + 2*w*(q*w)) * j -
      (q^2+w^2+m^2) * (q*j)) / j^2 = -2*q*P/j := by
  field_simp
  ring

end Flow

namespace RegularFlow
variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)
include h

theorem particle_energy_rate (x : ℝ) :
    HasDerivAt (particleEnergy w u X x)
      (-2 * dx u T (X T x) * Pressure.P (u T) (X T x) / dx X T x) T := by
  have dq := h.final.strain_deriv x
  rw [h.mean] at dq
  have dw := h.final.hw.particle (h.final.ode_at x)
  rw [h.final.equation] at dw
  have dj := (h.final.jacobian x).self_of_nhds
  have hj := (h.jac_pos x).ne'
  have he := ((((dq.fun_pow 2).fun_add (dw.fun_pow 2)).add_const (Fourier.mean (w 0) ^ 2)).fun_div dj hj)
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, along, jac] at he
  exact he.congr_deriv (top_energy hj)

theorem high_bound {x : ℝ} (hq : high u X x T (2 * K w)) :
    |w 0 x| * |w T (X T x)| ≤ dx u 0 x ^ 2 + w 0 x ^ 2 + Fourier.mean (w 0) ^ 2 := by
  have he := decreasing h.time (f := particleEnergy w u X x) (fun s hs => by
    have hs' := h.shrink hs
    have hk : 1 ≤ K w := threshold_bound _
    have hp : 0 ≤ dx u s (X s x) := by linarith only [hk,hq s hs]
    exact ⟨_, hs'.particle_energy_rate x, div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp)
        (hs'.final.curvature _).1) (hs'.jac_pos x).le⟩)
  have hj := h.jac_pos x
  rw [particleEnergy, particleEnergy, h.final.initial, h.initial_jets.1, div_one] at he
  refine le_trans ?_ he
  rw [le_div_iff₀ hj, h.advect, abs_mul, abs_of_pos hj, ← mul_assoc, ← sq, sq_abs]
  nlinarith only [sq_nonneg (dx u T (X T x)), sq_nonneg (Fourier.mean (w 0))]

theorem first_low (ht : Short w T) {x M : ℝ} (h₀ : |w 0 x| ≤ M)
    (hb : ∀ s ∈ Icc 0 T, high u X x s (2 * K w) → |w s (X s x)| ≤ M) :
    |w T (X T x)| ≤ M * exp 1 := by
  let B := Icc 0 T ∩ {s | dx u s (X s x) ≤ 2 * K w}
  have hc : Continuous (fun s => dx u s (X s x)) :=
    h.final.hu.space_smooth.along h.final.smooth x
  have hk : 1 ≤ K w := threshold_bound _
  by_cases hn : B.Nonempty
  · have hcompact : IsCompact B := isCompact_Icc.inter_right (isClosed_le hc continuous_const)
    obtain ⟨s,⟨hs,hq⟩,hmin⟩ := hcompact.exists_isMinOn hn continuousOn_id
    change dx u s (X s x) ≤ 2 * K w at hq
    have he := h.amplification ht hs (show dx u s (X s x) ≤ 3 * K w from
      by linarith only [hq,hk])
    refine he.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rcases hs.1.eq_or_lt with hs'|hs'
    · rw [← hs', h.first.initial]
      exact h₀
    apply hb s hs
    have hh : Ico 0 s ⊆ {t | 2 * K w ≤ dx u t (X t x)} := by
      intro t ht'
      change 2 * K w ≤ dx u t (X t x)
      exact le_of_not_ge fun h' => ht'.2.not_ge
        (isMinOn_iff.mp hmin t ⟨⟨ht'.1, ht'.2.le.trans hs.2⟩,h'⟩)
    have hz := closure_minimal hh (isClosed_le continuous_const hc)
    rw [closure_Ico hs'.ne] at hz
    exact fun _ hv => hz hv
  · have hm := (abs_nonneg _).trans h₀
    refine (hb T (right_mem_Icc.mpr h.time) fun s hs =>
      le_of_not_ge fun h' => hn ⟨s, hs,h'⟩).trans ?_
    exact le_mul_of_one_le_right hm (Real.one_le_exp_iff.mpr zero_le_one)

end RegularFlow
end DeGregorio

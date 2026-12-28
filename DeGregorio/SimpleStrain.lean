module
public import DeGregorio.StripPrice
public import DeGregorio.SimpleCore

/-! # Seventh-power strain estimate at a simple zero of the true solution -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

variable {w u X : Field} {T z C R a B s K : ℝ}

theorem simple_test (e : Expansion w u X T z) (k : Scale C R a)
    (m : Modulus u X T z R) (hq : dx u T (X T z) ≤ 48*R)
    (h₀ : 2*dx u 0 z ^2 ≤ a*C) (hz : w 0 z = 0)
    (p : Flux.Profile (w 0) B) (ha : 2*B*a ≤ 1)
    (hd : |deriv (w 0) z| = s) (hs : 1/R ≤ s)
    (hK : 8*s ≤ K) (hk : 1 ≤ K) :
    let b := trial C R (dx u T (X T z))/8
    ∃ σ, Tube.AtZero (w T) (w T) (X T z) K R b (s/8) σ ∧
      Tube.Inner (w T) (X T z) K (3*b) := by
  let J := dx X T z
  let d := trial C R (dx u T (X T z))
  have hj : 0 < J := e.flow.jac_pos z
  have hR := k.level
  have hs' := lt_of_lt_of_le (one_div_pos.mpr hR) hs
  have hp : 0 < d := k.trial_pos e.strain
  have h₁ : d/J ≤ a/R := (div_le_iff₀ hj).mpr
    ((k.seed_le e.strain hj h₀ e.quadratic).trans_eq (mul_comm _ _))
  have h₂ : 2*B*(d/J) ≤ s := by
    refine (mul_le_mul_of_nonneg_left h₁ (mul_pos two_pos p.pos).le).trans (le_trans ?_ hs)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ha hR.le
  have he : J * (d/J) = d := by field_simp
  have h₃ : d ≤ 1/16 := (k.trial_le hq).2
  have hb := e.coarse m k.big (by positivity) he.le h₃ (k.price e.strain)
  obtain ⟨σ,ho,hσ⟩ : ∃ σ, Moment.direction σ ∧ deriv (w 0) z = σ*s := by
    rcases le_total 0 (deriv (w 0) z) with he'|he'
    · rw [abs_of_nonneg he'] at hd
      exact ⟨1,Moment.right,by linarith⟩
    rw [abs_of_nonpos he'] at hd
    exact ⟨-1,Moment.left,by linarith⟩
  change ∃ σ, Tube.AtZero (w T) (w T) (X T z) K R (d/8) (s/8) σ ∧
    Tube.Inner (w T) (X T z) K (3*(d/8))
  refine ⟨σ,simple_tube e.flow hb p hz hσ ho hs' h₂ (by positivity)
    (by linarith only [pi_gt_three,h₃]) ?_ hK hk hR⟩
  change 8*(d/8) ≤ J*(d/J)
  linarith only [he]

theorem simple_strain (e : Expansion w u X T z) (k : Scale C R a)
    (m : Modulus u X T z R) (hq : dx u T (X T z) ≤ 48*R)
    (h₀ : 2*dx u 0 z ^2 ≤ a*C) (hz : w 0 z = 0)
    (p : Flux.Profile (w 0) B) (ha : 2*B*a ≤ 1)
    (hd : |deriv (w 0) z| = s) (hs : 1/R ≤ s)
    (hK : 8*s ≤ K) (hk : 1 ≤ K)
    (hr : 8192*C ≤ R) (hc : testConstant C * L R^3 ≤ K)
    (hm : 4*Fisher.mass (w T) ≤ dx u T (X T z))
    (hu : 4*K ≤ dx u T (X T z)) :
    s * dx u T (X T z)^7 ≤ 2048*K^2*R^2*Fisher.mass (w T)^3*
      (Ray.dissipation (w T)).toReal := by
  obtain ⟨σ,h,hi⟩ := simple_test e k m hq h₀ hz p ha hd hs hK hk
  have ht := k.trial_pos e.strain
  have hv := k.test_price (b := trial C R (dx u T (X T z))/8) hr e.strain (by linarith)
  have hf := e.flow.final
  have hl := h.high hi (by linarith [k.big]) (hf.hu.space_smooth.space T).continuous
    (hf.pu.space T) hf.strain.self_of_nhds hm hu
    (hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc k.level.le)
      (by positivity)))
  linarith only [hl]

end DeGregorio.Material

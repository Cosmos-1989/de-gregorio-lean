module
public import DeGregorio.AdaptiveSeed

/-! # One auxiliary strip for the original and the enlarged radii -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow Boost StrainTime


namespace Seed
variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)
variable {C : ℝ} {V : ℝ → ℝ} (hc : 1 ≤ C) (i : Improved u X T z R C V)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ t ∈ Icc 0 T, 0 ≤ V t)

include h e hr hc i hv hn

theorem adaptive_strip (ht : t ∈ Icc 0 T) :
    let N := inverseScale (base R) (along X (dx u) z) V t
    1 ≤ N ∧ 1 ≤ 512*d.divisor C R^2 * N * d.strip X R t := by
  let N := inverseScale (base R) (along X (dx u) z) V t
  let b := Boost.radius N (d.divisor C R)
  let J := dx X t z
  have k := d.divisor_bounds hr hc
  have hk : 0 < d.divisor C R := by linarith only [k.2.1]
  have hs := d.scale hr
  have ha := div_pos d.pos hs.level
  have hb := e.expands.shrink ht
  have hj : 0 < J := hb.flow.jac_pos z
  have hm := from_flow hb.flow d.zero hb.active
  have hn' (s) (hh : s ∈ Icc 0 t) := hn s (Icc_subset_Icc_right ht.2 hh)
  have he := inverse_bounds hm (by linarith only [hs.big] : 1 ≤ R) hn'
  have hN : 0 < N := zero_lt_one.trans_le he.1
  have hu := pow_le_pow_left₀ (abs_nonneg _) (h.start z d.zero) 2
  rw [sq_abs] at hu
  have hi := d.adaptive_fits hr hc he.1 he.2.1 hj
    (hb.quadratic.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu two_pos.le) hj.le))
  have hp : 0 < b := (small_radius he.1 k.2.1).1
  have hJ : J*(b/J) = b := by field_simp
  have hh := fine hb d.zero (i.shrink ht.2) hs.big (h.upper t ht z d.zero)
    (hv.mono (Icc_subset_Icc_right ht.2)) hn' hc k.1 k.2.1 (div_nonneg hp.le hj.le) hJ.le
  have ht' : b/J ≤ d.a/R := hi.1
  have hh' : b ≤ 1/L R^2 := hi.2
  have hw := transfer_size hb.flow ha hh (by linarith only [ht',ha])
    (show dx X t z*(b/J) ≤ 32*(1/L R^2) by
      change J*(b/J) ≤ 32*(1/L R^2)
      linarith only [hJ,hh',hp])
  change J*(b/J) ≤ 64*J*d.label X R t at hw
  have hh'' : 1/(N*d.divisor C R^2) ≤ 512*d.strip X R t := by
    change b ≤ _
    unfold strip
    change b ≤ 512*(J*d.label X R t/8)
    linarith only [hw,hJ]
  rw [div_le_iff₀ (by positivity)] at hh''
  exact ⟨he.1,hh''.trans_eq (by change _ = 512*d.divisor C R^2*N*d.strip X R t; ring)⟩

end Seed
end DeGregorio.Material

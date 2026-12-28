module
public import DeGregorio.BoostModulus
public import DeGregorio.StrainScale
public import DeGregorio.BasePowers

/-! # A pointwise charge to the past strain kernel -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material StrainTime Flow


def radius (N k : ℝ) := 1/(N*k^2)

variable {R V r q H N k u s : ℝ}

theorem square_charge (hk : 1 ≤ k) (hu : 1 ≤ u) (hn : 1 ≤ N)
    (hq : 0 < q) (hs : 0 < s) (hd : q*s ≤ 2*u)
    (hb : 0 ≤ r) (hr : r ≤ 4*radius N k*(1/u^2)) :
    N^3*q^4*r^3*(k*s)^4 ≤ 1024 := by
  have hp := zero_lt_one.trans_le hk
  have ht := zero_lt_one.trans_le hu
  have ha := zero_lt_one.trans_le hn
  have hc : r*(N*k^2*u^2) ≤ 4 := by
    unfold radius at hr
    field_simp at hr
    linarith only [hr]
  have h₁ := pow_le_pow_left₀ (by positivity) hc 3
  have h₂ := pow_le_pow_left₀ (by positivity) hd 4
  have h₃ : 1 ≤ k^2*u^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) (one_le_pow₀ hu)
  apply le_of_mul_le_mul_right _ (show 0 < k^2*u^6 by positivity)
  calc
    _ = (r*(N*k^2*u^2))^3 * (q*s)^4 := by ring
    _ ≤ 4^3*(2*u)^4 := mul_le_mul h₁ h₂ (by positivity) (by norm_num)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ u^4 by positivity)]

theorem charge (hk : 1 ≤ k) (hu : 1 ≤ u) (hn : 1 ≤ N)
    (hq : 0 < q) (hs : 0 < s) (hd : q*s ≤ 2*u)
    (hb : 0 ≤ r) (hr : r ≤ 4*radius N k*(1/u^2))
    (hR : 0 ≤ R) (hv : 0 ≤ V) (hh : 0 < H) (he : R^2*H ≤ N^3*q^4) :
    speed R V r ≤ (8/k)*(1/s+(V/s)/H) := by
  have hp := zero_lt_one.trans_le hk
  have hi := square_charge hk hu hn hq hs hd hb hr
  have ha : V ≤ H*(1+V/H)^4 := by
    have hj : 1 ≤ 1+V/H := le_add_of_nonneg_right (by positivity)
    have hl : V/H ≤ (1+V/H)^4 :=
      (le_add_of_nonneg_left zero_le_one).trans
        (by simpa using pow_le_pow_right₀ hj (by decide : 1 ≤ (4:ℕ)))
    rwa [mul_comm,← div_le_iff₀ hh]
  apply le_of_mul_le_mul_right _ (show 0 < k*s by positivity)
  rw [show 8/k*(1/s+V/s/H)*(k*s) = 8*(1+V/H) by field_simp]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ hh
  rw [mul_pow,speed_four hR hv hb]
  calc
    _ = R^2*H*(r^3*(k*s)^4)*V := by ring
    _ ≤ N^3*q^4*(r^3*(k*s)^4)*V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) hv
    _ ≤ 1024*V := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hi hv
    _ ≤ _ := by linarith only [ha,hv]

end DeGregorio.Boost

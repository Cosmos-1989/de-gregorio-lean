module
public import DeGregorio.StripPrice

/-! # Absorption at the two-fifths power by polynomial comparison -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

/-- The large branch has two powers of the total dissipation and
five powers of the scale. One can price the linear term at any
positive multiple of the dissipation. -/
theorem absorb_seventh {x Y D A : ℝ} (_hx : 0 ≤ x) (hy : 1 ≤ Y) (hd : 0 ≤ D) (ha : 1 ≤ A)
    (he : x^7 ≤ A*Y^5*D^2) : x ≤ A*Y + D := by
  by_cases he' : x ≤ D
  · exact he'.trans (le_add_of_nonneg_left
      (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hy)))
  have hp := hd.trans_lt (lt_of_not_ge he')
  have ha' := zero_le_one.trans ha
  have hy' := zero_le_one.trans hy
  have hu : x^5 ≤ A*Y^5 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
    rw [← pow_add]
    exact he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd (le_of_not_ge he') _) (by positivity))
  have hh : x^5 ≤ (A*Y)^5 := by
    rw [mul_pow]
    exact hu.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ ha (by decide : (5:ℕ) ≠ 0)) (by positivity))
  exact (le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity) hh).trans
    (le_add_of_nonneg_right hd)

def fee (P S : ℝ) := 48*P + 16*(P*S)^2 + 8*P*S + 2048*P^7*S^6

theorem fee_pos {P S : ℝ} (hp : 1 ≤ P) (hs : 1 ≤ S) : 0 < fee P S := by
  have h₁ := zero_lt_one.trans_le hp
  have h₂ := zero_lt_one.trans_le hs
  unfold fee
  positivity

theorem strain_price {P S s Q M B Y K R : ℝ}
    (hp : 1 ≤ P) (hs : 1 ≤ S) (h₀ : 0 ≤ s) (h₁ : s ≤ S)
    (hm : 1 ≤ M) (hb : 0 ≤ B) (hk : 1 ≤ K) (hy : K ≤ Y) (hr : 0 < R)
    (hc : K^2*R^2 ≤ Y^5) (hu : Q ≤ 48*R)
    (he : 1/R ≤ s → 4*M ≤ Q → 4*K ≤ Q → s * Q^7 ≤ 2048*K^2*R^2*M^3*B) :
    P * s * max Q 0 ≤ fee P S * Y + (M^3 + B) := by
  have hp' := zero_lt_one.trans_le hp
  have hs' := zero_lt_one.trans_le hs
  have hm' := zero_lt_one.trans_le hm
  have hk' := zero_lt_one.trans_le hk
  have hy' := hk'.trans_le hy
  have hy₁ := hk.trans hy
  have hd : 0 ≤ M^3+B := by positivity
  have up : fee P S ≤ fee P S * Y := le_mul_of_one_le_right (fee_pos hp hs).le hy₁
  have hmax : max Q 0 ≤ 48*R := max_le hu (by positivity)
  by_cases hl : 1/R ≤ s
  case neg =>
    have hv := (lt_div_iff₀ hr).mp (lt_of_not_ge hl)
    have hv' := mul_le_mul_of_nonneg_left hv.le hp'.le
    have ht : 48*P ≤ fee P S := by
      unfold fee
      linarith only [sq_nonneg (P*S),mul_pos hp' hs',show 0 < P^7*S^6 by positivity]
    refine (mul_le_mul_of_nonneg_left hmax (mul_nonneg hp'.le h₀)).trans ?_
    linarith only [hv',ht,up,hd]
  have hw := mul_le_mul_of_nonneg_left h₁ hp'.le
  by_cases hi : 4*M ≤ Q
  case neg =>
    have hq := max_le (le_of_not_ge hi) (by positivity : 0 ≤ 4*M)
    have hx : 16*(P*S)^2 ≤ fee P S := by
      unfold fee
      linarith only [hp',mul_pos hp' hs',show 0 < P^7*S^6 by positivity]
    refine (mul_le_mul hw hq (le_max_right _ _) (by positivity)).trans ?_
    linarith only [hx,up,hb,sq_nonneg (2*P*S-M),sq_nonneg (P*S),
      mul_le_mul_of_nonneg_left hm (sq_nonneg M)]
  by_cases hj : 4*K ≤ Q
  case neg =>
    have hq := max_le ((le_of_not_ge hj).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
      (by positivity : 0 ≤ 4*Y)
    have hx : 4*P*S ≤ fee P S := by
      unfold fee
      linarith only [hp',mul_pos hp' hs',sq_nonneg (P*S),show 0 < P^7*S^6 by positivity]
    refine (mul_le_mul hw hq (le_max_right _ _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hx hy'.le,hd]
  have hq : 0 < Q := by linarith
  rw [max_eq_left hq.le]
  have hv := he hl hi hj
  have ha : 1 ≤ 2048*P^7*S^6 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)) (one_le_pow₀ hs)
  have hx : 2048*P^7*S^6 ≤ fee P S := le_add_of_nonneg_left (by positivity)
  refine le_trans (absorb_seventh (by positivity) hy₁ hd ha ?_)
    (add_le_add_left (mul_le_mul_of_nonneg_right hx hy'.le) _)
  have ht : M^3*B ≤ (M^3+B)^2 := by
    linarith only [sq_nonneg (M^3),sq_nonneg B,show 0 ≤ M^3*B by positivity]
  calc
    _ = P^7*s^6*(s*Q^7) := by ring
    _ ≤ P^7*S^6*(2048*K^2*R^2*M^3*B) := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ _) (by positivity))
      hv (by positivity) (by positivity)
    _ = 2048*P^7*S^6 * (K^2*R^2) * (M^3*B) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) ht
      (by positivity) (by positivity)

end DeGregorio.Material

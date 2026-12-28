module
public import DeGregorio.ActiveLevel

/-! # A pointwise seven-halves moment with an integrable right hand side -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


def multiplier (γ : ℝ) := 448 + 16/√γ

theorem mult_large (γ : ℝ) : 448 ≤ multiplier γ :=
  le_add_of_nonneg_right (by positivity)

variable {R K M D Q γ E : ℝ}

theorem low_moment (hr : 1 ≤ R) (hq : 0 ≤ Q) (hu : Q ≤ 48*R) (h : Q ≤ 4*M) :
    √(Q^7) ≤ 448*R*M^3 := by
  have hp := zero_lt_one.trans_le hr
  have hs : √Q ≤ 7*R := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by nlinarith only [hu,hr]⟩
  have ht := pow_le_pow_left₀ hq h 3
  rw [show Q^7 = (Q^3)^2*Q by ring,sqrt_mul (by positivity),sqrt_sq (by positivity)]
  exact (mul_le_mul ht hs (sqrt_nonneg _) (by linarith only [ht,pow_nonneg hq 3])).trans_eq
    (by ring)

theorem high_moment (hr : 1 ≤ R) (hk : 1 ≤ K) (hg : 0 < γ) (hm : 1 ≤ M)
    (hd : 0 ≤ D) (he : M^3+D ≤ E)
    (h : γ*Q^7 ≤ 256*K^2*R^2*M^3*D) :
    √(Q^7) ≤ (16/√γ)*K*R*E := by
  have hh := zero_lt_one.trans_le hm
  have h₁ := zero_lt_one.trans_le hr
  have h₂ := zero_lt_one.trans_le hk
  have h₃ : M^3*D ≤ E^2 := by
    rw [sq]
    exact mul_le_mul (by linarith) (by linarith only [he,pow_nonneg hh.le 3]) hd
      (by linarith only [he,hd,pow_nonneg hh.le 3])
  have hv : 0 ≤ E := by linarith only [he,hd,pow_nonneg hh.le 3]
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,mul_pow,mul_pow,div_pow,sq_sqrt hg.le]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 256*K^2*R^2 by positivity)]

theorem moment_density (hr : 1 ≤ R) (hk : 1 ≤ K) (hg : 0 < γ) (hm : 1 ≤ M)
    (hd : 0 ≤ D) (he : M^3+D ≤ E) (hq : 1 ≤ Q) (hu : Q ≤ 48*R)
    (h : 4*M ≤ Q → 4*K ≤ Q → γ*Q^7 ≤ 256*K^2*R^2*M^3*D) :
    √(Q^7) ≤ multiplier γ*K^3*R*E := by
  have hh := zero_lt_one.trans_le hm
  have h₁ := zero_lt_one.trans_le hr
  have h₂ := zero_lt_one.trans_le hk
  have hv : M^3 ≤ E := by linarith only [he,hd]
  have hw := (one_le_pow₀ hm (n:=3)).trans hv
  have hy := zero_lt_one.trans_le hw
  have hl := mult_large γ
  have hp : 0 < multiplier γ := by linarith
  have hc := mul_le_mul_of_nonneg_right hl (pow_nonneg h₂.le 3)
  have ha : 448 ≤ multiplier γ*K^3 := by linarith only [hc,one_le_pow₀ hk (n:=3)]
  rcases le_total Q (4*M) with hm'|hm'
  · exact (low_moment hr (zero_le_one.trans hq) hu hm').trans
      (mul_le_mul (mul_le_mul_of_nonneg_right ha h₁.le) hv (by positivity) (by positivity))
  rcases le_total Q (4*K) with hk'|hk'
  · apply (low_moment hr (zero_le_one.trans hq) hu hk').trans
    linarith only [mul_le_mul_of_nonneg_right hc h₁.le,
      le_mul_of_one_le_right (show 0 ≤ multiplier γ*K^3*R by positivity) hw]
  apply (high_moment hr hk hg hm hd he (h hm' hk')).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
    (le_add_of_nonneg_left (by norm_num)) (le_self_pow₀ hk (by decide)) h₂.le hp.le) h₁.le) hy.le

end DeGregorio.Material

module
public import DeGregorio.ShellBounds

/-! # Combining the tested mass with the pressure bound -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

structure Tube (f g : ℝ → ℝ) (K R P D N M : ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  nf : ∀ r, 0 < r → 0 ≤ f r
  ng : ∀ r, 0 < r → 0 ≤ g r
  k : 1 ≤ K
  r : 0 < R
  p : 0 ≤ P
  d : 0 ≤ D
  n : 0 < N
  small : ∀ t ∈ Ioc (0:ℝ) 1, mass f t ≤ K*R*t^2
  pressure : ∀ t ∈ Ioc (0:ℝ) 1, mass f t ≤ K*√P*t ∧ mass g t ≤ K*√P*t
  tested : ∀ t ∈ Ioc (0:ℝ) 1, (mass f t ≤ K*t^2 ∧ mass g t ≤ K*t^2) ∨
    mass g t ≤ K*(√D*N*t^2*√t + t^2/R)
  large : ∀ t : ℝ, 1 < t → mass f t ≤ M*t ∧ mass g t ≤ M*t

theorem young {P D b N : ℝ} (hp : 0 ≤ P) (hd : 0 ≤ D) (hb : 0 < b) (hn : 0 < N) :
    2*√P*√D*N*√(b/N) ≤ P*N/b + b^2*D := by
  have he : (√P * √D * N * √(b/N))^2 = P*N/b*(b^2*D) := by
    rw [mul_pow,mul_pow,mul_pow,sq_sqrt hp,sq_sqrt hd,sq_sqrt (by positivity)]
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [show 2*√P*√D*N*√(b/N) = 2*(√P*√D*N*√(b/N)) by ring,mul_pow,he]
  linarith only [sq_nonneg (P*N/b - b^2*D)]

namespace Tube
variable {f g : ℝ → ℝ} {K R P D N M : ℝ} (h : Tube f g K R P D N M)
include h

theorem bounds : Bounds f g (K^2) (K^2*√P*√D*N) (K^2*P) (M^2) := by
  have hk := zero_lt_one.trans_le h.k
  have hn := h.n
  have hp := h.p
  have hr := h.r
  refine ⟨h.cf,h.cg,h.nf,h.ng,sq_nonneg _,by positivity,by positivity,sq_nonneg _,?_,?_,?_⟩
  · intro t ht
    have ht' := ht.1
    have hg := mass_nonneg h.ng ht'.le
    rcases h.tested t ht with hd|hd
    · refine (mul_le_mul hd.1 hd.2 hg (by positivity)).trans ?_
      exact (show K*t^2 * (K*t^2) = K^2*t^4 by ring).le.trans
        (le_add_of_nonneg_right (by positivity))
    have h₁ := h.pressure t ht
    refine (mul_le_mul_of_nonneg_left hd (mass_nonneg h.nf ht'.le)).trans ?_
    have hu := mul_le_mul_of_nonneg_right h₁.1
      (show 0 ≤ K*(√D*N*t^2*√t) by positivity)
    have hv := mul_le_mul_of_nonneg_right (h.small t ht) (show 0 ≤ K*(t^2/R) by positivity)
    have he : K*R*t^2 * (K*(t^2/R)) = K^2*t^4 := by field_simp
    linarith only [hu,hv,he]
  · intro t ht
    obtain ⟨hf,hg⟩ := h.pressure t ht
    have hh := mass_nonneg h.ng ht.1.le
    exact (mul_le_mul hf hg hh ((mass_nonneg h.nf ht.1.le).trans hf)).trans_eq
      (by rw [← sq,mul_pow,mul_pow,sq_sqrt hp])
  · intro t ht
    obtain ⟨hf,hg⟩ := h.large t ht
    have hh := mass_nonneg h.ng (by linarith : 0 ≤ t)
    exact (mul_le_mul hf hg hh (hh.trans hg)).trans_eq (by ring)

theorem estimate {b : ℝ} (hb : 0 < b) :
    Integrable (pair f g) quadrant ∧ (∫ p, pair f g p ∂quadrant) ≤
      6*K^2*((1+M^2) + P*N/b + b^2*D) := by
  obtain ⟨hi,he⟩ := h.bounds.split (div_pos hb h.n)
  have hy := mul_le_mul_of_nonneg_left (young h.p h.d hb h.n) (sq_nonneg K)
  have hk := one_le_pow₀ (n:=2) h.k
  have ht := mul_le_mul_of_nonneg_right hk (sq_nonneg M)
  refine ⟨hi,he.trans ?_⟩
  rw [div_div_eq_mul_div]
  have hd := mul_nonneg (sq_nonneg K) (mul_nonneg (sq_nonneg b) h.d)
  simp only [div_eq_mul_inv] at hy ⊢
  linarith only [hy,ht,sq_nonneg K,hd,sq_nonneg M]

end Tube
end DeGregorio.Shell

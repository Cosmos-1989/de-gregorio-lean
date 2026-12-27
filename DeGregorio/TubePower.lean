module
public import DeGregorio.TubeStrain

/-! # A seventh power estimate without selection of an annulus -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

variable {w q : ℝ → ℝ} {z K R d B N b : ℝ}

theorem short {f : ℝ → ℝ} (hf : Continuous f)
    (hk : 0 ≤ K) (ht : ∀ x, |x-z| ≤ d → |f x| ≤ |x-z| * K)
    (hb : 0 ≤ b) (hu : b ≤ d) :
    Shell.testedMass f z b ≤ 2*K*b^2 := by
  have he (x) (hx : |x-z| ≤ b) := ht x (hx.trans hu)
  have ha := Shell.arm_linear hf abs_one hb hk he
  have hl := Shell.arm_linear hf (by norm_num : |(-1:ℝ)| = 1) hb hk he
  rw [Shell.testedMass,Shell.tested,show 2*K*b^2 = K*b^2 + K*b^2 by ring]
  exact add_le_add ((Shell.neg_mass (Shell.arm_cont hf _ _) hb).trans ha)
    ((Shell.pos_mass (Shell.arm_cont hf _ _) hb).trans hl)

structure Inner (w : ℝ → ℝ) (z K d : ℝ) : Prop where
  smooth : SmoothDatum w
  k : 1 ≤ K
  local_bound : ∀ x, |x-z| ≤ d → |w x| ≤ |x-z| * K

theorem quadratic (h : Inner w z K d) (ht : Shell.Test w z K R d B N)
    (hr : 1 ≤ R) (hn : 0 < N) (hb : b ∈ Ioc (0:ℝ) 1) :
    ∀ t ∈ Ioc (0:ℝ) b, Shell.testedMass w z t ≤ (2*K+K*√B*N*√b)*t^2 := by
  intro t he
  have hk := zero_lt_one.trans_le h.k
  rcases le_or_gt t d with hh|hh
  · exact (short h.smooth.1.continuous hk.le h.local_bound he.1.le hh).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  refine (ht t ⟨he.1,he.2.trans hb.2⟩ hh).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg t) hr) hk.le
  have h₂ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt he.2) (show 0 ≤ K*√B*N*t^2 by positivity)
  linarith only [h₁,h₂,mul_nonneg hk.le (sq_nonneg t)]

theorem fifth (h : Inner w z K d) (ht : Shell.Test w z K R d B N)
    (hr : 1 ≤ R) (hn : 0 < N) (hd : 0 ≤ B)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert w q)
    (hm : 4*Fisher.mass w ≤ q z) (hk : 4*K ≤ q z) :
    (q z)^5 ≤ 256*K^2*N^2*Fisher.mass w^3*B := by
  have hm' := Fisher.mass_pos w
  have hp' : 0 < q z := by linarith
  let b := 4*Fisher.mass w / q z
  have hb : b ∈ Ioc (0:ℝ) 1 := ⟨div_pos (by positivity) hp',(div_le_one hp').mpr hm⟩
  have he := strain h.smooth hq hp hh hb.1 (quadratic h ht hr hn hb)
  have hid : 4*Fisher.mass w / b = q z := by unfold b; field_simp
  rw [hid] at he
  have hu : q z ≤ 2*K*√B*N*√b*b := by
    linarith only [he,mul_le_mul_of_nonneg_right hb.2 (zero_le_one.trans h.k),
      hk,mul_le_mul_of_nonneg_right pi_gt_three.le hp'.le]
  have ht' := pow_le_pow_left₀ hp'.le hu 2
  simp only [mul_pow,sq_sqrt hd,sq_sqrt hb.1.le] at ht'
  unfold b at ht'
  field_simp at ht'
  linarith only [ht']

theorem seventh (h : Inner w z K d) (ht : Shell.Test w z K R d B N)
    (hr : 1 ≤ R) (hn : 0 < N) (hd : 0 ≤ B)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert w q)
    (hm : 4*Fisher.mass w ≤ q z) (hk : 4*K ≤ q z) {S : ℝ}
    (hs : 0 ≤ S) (ho : S*(N*q z)^2 ≤ R^2) :
    S*(q z)^7 ≤ 256*K^2*R^2*Fisher.mass w^3*B := by
  have he := fifth h ht hr hn hd hq hp hh hm hk
  have hu := mul_le_mul_of_nonneg_left he (mul_nonneg hs (sq_nonneg (q z)))
  have ht' := Fisher.mass_pos w
  have hv := mul_le_mul_of_nonneg_left ho (show 0 ≤ 256*K^2*Fisher.mass w^3*B by positivity)
  linarith only [hu,hv]

end DeGregorio.Tube

module
public import DeGregorio.MassBalance

/-!
# Cubic control of the total mass by the ordered dissipation
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

theorem two_masses {m n c B M : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hc : 0 < c) (hM : 0 ≤ M) (hmean : |m-n| ≤ 2*π*M)
    (hB : n * (c * m^2) ≤ B) :
    (1+(m+n))^3 ≤ ((2+4*π*M)^3 + 512/c) * (1+B) := by
  have hb := (show 0 ≤ n * (c*m^2) by positivity).trans hB
  have hg : 0 < (2+4*π*M)^3 := by positivity
  have hk : 0 < 512/c := by positivity
  by_cases hh : m+n ≤ 1+4*π*M
  · refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m+n))
      (show 1+(m+n) ≤ 2+4*π*M by linarith) 3).trans ?_
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hb) |>.trans'
      (le_add_of_nonneg_right hk.le)
  have hm' : 1+(m+n) ≤ 8*m := by linarith [(abs_le.mp hmean).1]
  have hn' : 1+(m+n) ≤ 8*n := by linarith [(abs_le.mp hmean).2]
  have ht : (1+(m+n))^3 ≤ 8*n * (8*m)^2 := by
    rw [pow_succ']
    exact mul_le_mul hn' (pow_le_pow_left₀ (by positivity) hm' _) (by positivity) (by positivity)
  refine ht.trans ?_
  rw [show 8*n * (8*m)^2 = 512/c * (n*(c*m^2)) by field_simp; ring]
  exact mul_le_mul (le_add_of_nonneg_left hg.le)
    (hB.trans (le_add_of_nonneg_left zero_le_one)) (by positivity) (by positivity)

theorem cubic_mass (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ → ℝ, Continuous v → Function.Periodic v (2*π) →
      |(1/(2*π)) * (∫ x in (0 : ℝ)..2*π, v x)| ≤ M → dissipation v ≠ ⊤ →
      (1 + (∫ x in (0 : ℝ)..2*π, |v x|))^3 ≤ C * (1+(dissipation v).toReal) := by
  obtain ⟨c,hc,h⟩ := dissipates
  refine ⟨(2+4*π*M)^3 + 512/c, by positivity, fun v hv hp hm hd => ?_⟩
  have hi := (ENNReal.ofReal_le_iff_le_toReal hd).mp (h v hv hp)
  obtain ⟨ha,hb,he,hf⟩ := sign_masses hv
  rw [← he]
  refine two_masses ha hb hc hM ?_ hi
  rw [hf,mul_comm (2*π)]
  rw [one_div, inv_mul_eq_div, abs_div,abs_of_pos two_pi_pos,div_le_iff₀ two_pi_pos] at hm
  exact hm

end DeGregorio.Ray

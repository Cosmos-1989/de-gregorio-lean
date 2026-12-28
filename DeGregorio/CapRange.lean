module
public import DeGregorio.InitialReserve
public import DeGregorio.Isolation

/-! # Choosing the first label radius independently of the final time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {R a : ℝ}

theorem cap_range (hr : 1024 ≤ R) : 1/R ≤ 1/L R^2 ∧ 1/L R^2 ≤ 1/16 := by
  have hp : 0 < R := by linarith
  have h₁ : 3 ≤ log R := by
    rw [le_log_iff_exp_le hp,show (3:ℝ) = (6:ℕ)*(1/2:ℝ) by norm_num,exp_natCast_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (exp_half le_rfl) 6).trans (by linarith)
  have h₂ : 4 ≤ √(√R) := by
    rw [le_sqrt (by norm_num) (sqrt_nonneg _),le_sqrt (by norm_num) hp.le]
    linarith
  have h₃ := log_le_sub_one_of_pos (show 0 < √(√R) by positivity)
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hp.le] at h₃
  have h₄ : 4 ≤ L R := by unfold L; linarith
  have h₅ : L R ≤ √R := by
    unfold L
    nlinarith only [h₂,h₃,sq_sqrt (sqrt_nonneg R)]
  have h₆ : L R^2 ≤ R :=
    (pow_le_pow_left₀ (by linarith : 0 ≤ L R) h₅ 2).trans_eq (sq_sqrt hp.le)
  exact ⟨one_div_le_one_div_of_le (pow_pos (by linarith : 0 < L R) _) h₆,
    one_div_le_one_div_of_le (by norm_num) (by nlinarith only [h₄])⟩

theorem fine_small (hr : 1 ≤ R) (ha : 0 < a) (hl : 1/a ≤ R) : fineCut R ≤ a/R := by
  have hp := zero_lt_one.trans_le hr
  have hb : 1/R ≤ a := by rw [div_le_iff₀ ha,mul_comm] at hl; rwa [div_le_iff₀ hp]
  have he : cutoff R ≤ 1/R := by
    rw [cutoff,← one_div]
    exact one_div_le_one_div_of_le hp (le_self_pow₀ hr (by decide))
  unfold fineCut
  rw [sq,div_eq_mul_one_div a]
  exact mul_le_mul (he.trans hb) he (by unfold cutoff; positivity) ha.le

theorem isolation_radius {f : ℝ → ℝ} {z : ℝ} (h : IsolatedZero f z) :
    ∃ d > 0, ∀ x, |x-z| ≤ 32*d → f x = 0 → x = z := by
  obtain ⟨b,hb,hs⟩ := Metric.mem_nhds_iff.mp h.2
  refine ⟨b/64,by positivity,fun x hx => hs ?_⟩
  rw [Metric.mem_ball,Real.dist_eq]
  linarith

end DeGregorio.Material

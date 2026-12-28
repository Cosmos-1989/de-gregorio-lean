module
public import DeGregorio.ThreeQuarter
public import DeGregorio.StrainSplit

/-! # A capped linear majorant for both translated poles -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Line


variable {f : ℝ → ℝ} {z x r A t P : ℝ}

theorem rho_identity (hr : 0 ≤ r) : rho r*√(√r) = r := by
  rw [rho,← sqrt_mul (by positivity),mul_assoc,← sq,sq_sqrt hr,← sq,sqrt_sq hr]

theorem rho_cap (hr : 0 < r) (ht : 0 ≤ t) :
    rho t*√(√r) ≤ max r t := by
  rcases le_total r t with hh|hh
  · exact ((mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt hh))
      (rho_nn t)).trans_eq (rho_identity ht)).trans (le_max_right ..)
  exact ((mul_le_mul_of_nonneg_right (rho_mono ht hh)
    (sqrt_nonneg _)).trans_eq (rho_identity hr.le)).trans (le_max_left ..)

theorem holder.capped (h : holder f z A) (ha : 0 ≤ A) (hr : 0 < r) (hu : r ≤ 1/4)
    (v : ℝ) :
    |f v| ≤ max r |v-z| * (A/√(√r)) ∧ |f v| ≤ 2*π*(A/√(√r)) := by
  constructor
  · apply (h v).1.trans
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,mul_comm (max _ _)]
    exact mul_le_mul_of_nonneg_left (rho_cap hr (abs_nonneg _)) ha
  have he : √(√r) ≤ 1 := by
    rw [sqrt_le_iff,sqrt_le_iff]
    exact ⟨by norm_num,by norm_num,by linarith⟩
  apply (h v).2.trans
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh := mul_le_of_le_one_right (show 0 ≤ 4*A by positivity) he
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [pi_gt_three]) ha)

theorem holder.near (h : holder f z A) (ha : 0 ≤ A) (hr : 0 < r)
    (hx : |x-z| ≤ r) (t : ℝ) (ht : |t| ≤ r) : |f (x+t)| ≤ 2*A*rho r := by
  have hb : |x+t-z| ≤ 2*r := by
    rw [show x+t-z = (x-z)+t by ring]
    linarith only [abs_add_le (x-z) t,hx,ht]
  have hv := rho_cap hr (abs_nonneg (x+t-z))
  have hg : rho |x+t-z| ≤ 2*rho r := by
    apply le_of_mul_le_mul_right _ (show 0 < √(√r) by positivity)
    rw [mul_assoc,rho_identity hr.le]
    exact hv.trans (max_le (by linarith only [hr]) hb)
  exact (h _).1.trans ((mul_le_mul_of_nonneg_left hg ha).trans_eq (by ring))

theorem holder.outer (h : holder f z A) (ha : 0 ≤ A) (hr : 0 < r)
    (hu : r ≤ 1/4) (hd : |x-z| = r) (ht : Flux.Test f P) :
    |(transform f x - band f r x) - (transform f z - band f r z)| ≤
      256*A*rho r*|log r| := by
  apply (ht.outer_capped hr (by positivity : 0 ≤ A/√(√r)) hu hd
    (h.capped ha hr hu)).trans_eq
  have he : A/√(√r)*r = A*rho r := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity),mul_assoc,rho_identity hr.le]
  linarith only [congrArg (fun a => a*|log r|) he]

end DeGregorio.Boost

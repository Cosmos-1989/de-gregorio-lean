module
public import DeGregorio.CenterComparison
public import DeGregorio.MomentStatement

/-! # Uniform domination of the signed centered form on compact time intervals -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Moment


variable {f : ℝ → ℝ} {z r D M : ℝ}

theorem opp_sup (hr : 0 < r)
    (hh : ∀ x, |x-z| ≤ r → |f x| ≤ D) :
    ‖through opp f z r‖ ≤ D^2/r^2 := by
  have hn := (abs_nonneg _).trans (hh z (by simpa using hr.le))
  have hd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=z-r) (b:=z)
    (f:=fun x => opp (f x) (f (x+r))) (C:=D^2) (by
      intro x hx
      rw [uIoc_of_le (sub_le_self _ hr.le)] at hx
      rw [norm_eq_abs,opp,abs_mul,abs_neg,sq]
      exact mul_le_mul (hh _ (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩))
        (hh _ (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)) (abs_nonneg _) hn)
  rw [sub_sub_cancel,abs_of_pos hr] at hd
  rw [through,norm_div,norm_eq_abs (r^3),abs_of_pos (pow_pos hr _)]
  exact (div_le_div_of_nonneg_right hd (pow_nonneg hr.le _)).trans_eq (by field_simp)

theorem opp_cost (hl : Flux.Lip f D) (hd : 0 ≤ D) (hm : ∀ x, |f x| ≤ M) (hz : f z = 0)
    (hr : 0 < r) : ‖through opp f z r‖ ≤ majorant (D^2) (M^2) r := by
  unfold majorant
  split
  · refine (opp_sup (f:=f) (z:=z) (D:=D*r) hr ?_).trans_eq (by field_simp)
    intro x hx
    have he := hl x z
    rw [hz,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left hx hd)
  exact (opp_sup hr (fun x _ => hm x)).trans (div_le_div_of_nonneg_right
    (by linarith only [sq_nonneg M]) (sq_nonneg _))

end DeGregorio.Crossing

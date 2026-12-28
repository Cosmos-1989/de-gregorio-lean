module
public import DeGregorio.ShortPairs
public import DeGregorio.InsertLinear
public import DeGregorio.FlowMaximum
public import DeGregorio.Advection
public import DeGregorio.Energy

/-! # Usable bounds at a single level of the Fisher functional -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher


def Available (f : ℝ → ℝ) (R : ℝ) :=
  ∃ B c S, Control f B c S ∧ budget f B c + 4*S ≤ R ∧ 4*chargeSum f c ≤ R

variable {f q : ℝ → ℝ} {R B z x : ℝ} {w u X : Field} {T : ℝ}

theorem available_of_level (h : RegularFlow w u X T) {c K₀ K₁ : ℝ}
    (hc : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
    (hr : running (current w X c K₀ K₁) T ≤ R) (hs : 4*chargeSum (w 0) c ≤ R) :
    ∀ t ∈ Icc 0 T, Available (w t) R := by
  intro t hy
  have hl := h.uniform_levels hc hk ht t hy
  refine ⟨_,_,_,hl.data,hl.available.trans ((running_dominates (h.current_cont hc hk K₁) hy).trans hr),?_⟩
  rwa [(h.shrink hy).conserved_charge]

namespace Available
variable (a : Available f R)
include a

theorem linear (hz : f z = 0) (x : ℝ) : |f x| ≤ R*|x-z| := by
  obtain ⟨_,_,_,h,h₁,_⟩ := a
  rw [mul_comm]
  exact (h.linear hz x).1.trans (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))

theorem pairs {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) : Flux.mass f r ≤ 2*R^2*r^3 := by
  obtain ⟨B,c,S,h,h₁,h₂⟩ := a
  have h₃ := h.short_pairs hr.1 (by linarith only [hr.2,pi_gt_three])
  have hn := h.nonneg
  have hs := h.S_nonneg
  have hh : 0 ≤ R := by linarith
  exact h₃.trans ((mul_le_mul (by linarith only [h₁,h₂,hs] :
    budget f B c+4*chargeSum f c ≤ 2*R) (mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ r^3 from (pow_pos hr.1 _).le)) (by have := hr.1; positivity) (by positivity)).trans_eq
      (by ring))

theorem square : Energy.mass (deriv f) ≤ 8*R^2 := by
  obtain ⟨B,c,S,h,h₁,_⟩ := a
  have hi := h.local_energy (left_mem_Icc.mpr (le_add_of_nonneg_right (a:=c) two_pi_pos.le))
    h.root (by simp : c+2*π-c ≤ 2*π)
  have hp : Function.Periodic (fun x => (deriv f x)^2) (2*π) :=
    fun x => congrArg (fun y => y^2) (periodic_deriv h.smooth.2 x)
  rw [Fisher.energy,hp.intervalIntegral_add_eq c 0,zero_add,add_sub_cancel_left] at hi
  have hn := h.nonneg
  have hs := h.S_nonneg
  exact hi.trans (mul_le_mul (by linarith [pi_lt_four] : 2*π ≤ 8)
    (pow_le_pow_left₀ (by positivity) h₁ 2) (sq_nonneg _) (by norm_num))

theorem derivative_square (hq : SmoothDatum q) (hh : Hilbert f q) :
    Energy.mass (deriv q) ≤ 8*R^2 := by
  have hs := a.square
  obtain ⟨_,_,_,h,_⟩ := a
  exact (Energy.hilbert h.smooth.derivative.1.continuous hq.derivative.1.continuous
    (Fourier.derivative_hilbert h.smooth hq hh)).trans hs

end Available

theorem half_power (hq : SmoothDatum q) (hr : 0 ≤ R)
    (hh : Energy.mass (deriv q) ≤ 8*R^2) (x y : ℝ) :
    |q x-q y| ≤ 4*R*√|x-y| := by
  suffices ∀ a b, a ≤ b → b-a ≤ 2*π → |q a-q b| ≤ 4*R*√(b-a) by
    let a := wrap y x
    have ha := (wrap_info y x).1
    have he := wrap_dist x y
    rw [← shift hq.2 y x]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_le_sqrt he)
      (show 0 ≤ 4*R by positivity))
    rcases le_total y a with hl|hl
    · rw [abs_sub_comm (q _),abs_of_nonneg (sub_nonneg.mpr hl)]
      exact this y a hl (by linarith [le_abs_self (a-y),show |a-y| ≤ π from ha,pi_pos])
    rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub]
    exact this a y hl (by linarith [neg_le_abs (a-y),show |a-y| ≤ π from ha,pi_pos])
  intro a b ha hb
  rcases ha.eq_or_lt with rfl|he
  · simp
  have hd := sub_pos.mpr he
  have hp : Function.Periodic (fun t => (deriv q t)^2) (2*π) :=
    fun t => congrArg (fun u => u^2) (periodic_deriv hq.2 t)
  have hv := window_le_period hp (fun _ => sq_nonneg _)
    (fun _ _ _ => (hq.derivative.1.continuous.pow 2).intervalIntegrable _ _) 0 he.le hb
  rw [zero_add] at hv
  have hm := difference_energy hq (show 0 < (b-a)/2 by positivity)
    (by linarith : a ≤ (a+b)/2-(b-a)/2) (by linarith : (a+b)/2+(b-a)/2 ≤ b)
  rw [show (a+b)/2-(b-a)/2 = a by ring,show (a+b)/2+(b-a)/2=b by ring,
    show 2*((b-a)/2) = b-a by ring] at hm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,sq_sqrt hd.le]
  linarith only [hm,mul_le_mul_of_nonneg_left (show Fisher.energy q a b ≤ 8*R^2 from
    hv.trans hh) hd.le,mul_nonneg hd.le (sq_nonneg R)]

end DeGregorio.Material

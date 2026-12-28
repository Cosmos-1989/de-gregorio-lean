module
public import DeGregorio.RayAmplitude
public import DeGregorio.InsertLinear

/-! # From absolute mass growth to a three-quarter power estimate -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Moment


def rho (r : ℝ) := √(r*√r)
def holder (f : ℝ → ℝ) (z A : ℝ) :=
  ∀ x, |f x| ≤ A*rho |x-z| ∧ |f x| ≤ 4*A

variable {r a : ℝ}

theorem rho_nn (r : ℝ) : 0 ≤ rho r := sqrt_nonneg _

theorem rho_mono (ha : 0 ≤ a) (he : a ≤ r) : rho a ≤ rho r :=
  sqrt_le_sqrt (mul_le_mul he (sqrt_le_sqrt he) (sqrt_nonneg _) (ha.trans he))

theorem rho_four (hr : 0 ≤ r) : rho r^4 = r^3 := by
  rw [show rho r^4 = (rho r^2)^2 by ring,rho,sq_sqrt (by positivity),mul_pow,sq_sqrt hr]
  ring

theorem rho_bounds (hr : 0 ≤ r) (hu : r ≤ π) : r ≤ 2*rho r ∧ rho r ≤ 4 := by
  have hs : √r ≤ 2 := by rw [sqrt_le_iff]; exact ⟨by norm_num,by linarith [pi_lt_four]⟩
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg two_pos.le (rho_nn r))
    rw [mul_pow,rho,sq_sqrt (by positivity)]
    have hh := mul_le_mul_of_nonneg_right hs (sqrt_nonneg r)
    rw [← sq (√r),sq_sqrt hr] at hh
    linarith only [hr,mul_le_mul_of_nonneg_left hh hr,mul_nonneg hr (sqrt_nonneg r)]
  rw [rho,sqrt_le_iff]
  exact ⟨by norm_num,(mul_le_mul (hu.trans pi_lt_four.le) hs (sqrt_nonneg _)
    (by norm_num)).trans (by norm_num)⟩

variable {f : ℝ → ℝ} {B c S z R H x y : ℝ}

theorem interval_variation (g : Control f B c S) (hc : budget f B c ≤ R)
    (hr : 0 < R) (hh : 0 < H) (h : a < r) (hu : r-a ≤ π)
    (hm : (∫ v in a..r, |f v|) ≤ H*((r-a)*√(r-a))) :
    |f r-f a| ≤ (√(H*R)+4*S)*rho (r-a) := by
  have ht := sub_pos.mpr h
  have hv : variation f a r ≤ √(H*((r-a)*√(r-a))*R)+2*(r-a)*S := by
    apply optimize hr (by positivity)
    intro t he
    linarith only [g.variation_le h.le (by linarith only [hu,pi_pos]) he,
      mul_le_mul_of_nonneg_left hm (sq_nonneg t),hc]
  have hp : √(H*((r-a)*√(r-a))*R) = √(H*R)*rho (r-a) := by
    rw [rho,← sqrt_mul (by positivity : 0 ≤ H*R)]
    congr 1
    ring
  linarith only [g.difference h.le,hv,hp,
    mul_le_mul_of_nonneg_right (rho_bounds ht.le hu).1 g.S_nonneg]

theorem point_bound (g : Control f B c S) (hc : budget f B c ≤ R) (hr : 0 < R)
    (hz : f z = 0) (hh : 0 < H) (hm : MassBound f z H) (hx : |x-z| ≤ π) :
    |f x| ≤ (√(H*R)+4*S)*rho |x-z| := by
  rcases lt_trichotomy z x with hd|rfl|hd
  · rw [abs_of_pos (sub_pos.mpr hd)] at hx ⊢
    have hp := hm 1 right (x-z) ⟨sub_pos.mpr hd,by linarith only [hx,pi_pos]⟩
    simp only [oriented,one_mul] at hp
    rw [intervalIntegral.integral_comp_add_left (fun x => |f x|) z,add_zero,
      show z+(x-z) = x by ring] at hp
    simpa only [hz,sub_zero] using interval_variation g hc hr hh hd hx hp
  · simp [hz,rho]
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr hd)] at hx ⊢
  have hp := hm (-1) left (z-x) ⟨sub_pos.mpr hd,by linarith only [hx,pi_pos]⟩
  simp only [oriented,neg_one_mul,abs_neg,← sub_eq_add_neg] at hp
  rw [intervalIntegral.integral_comp_sub_left (fun x => |f x|) z,sub_zero,sub_sub_cancel] at hp
  simpa only [hz,zero_sub,abs_neg] using interval_variation g hc hr hh hd hx hp

theorem three_quarters (g : Control f B c S) (hc : budget f B c ≤ R) (hr : 0 < R)
    (hz : f z = 0) (hh : 0 < H) (hm : MassBound f z H) :
    holder f z (√(H*R)+4*S) := by
  intro x
  have hd := (wrap_info z x).1
  have hs := g.S_nonneg
  have hp := point_bound g hc hr hz hh hm hd
  rw [← shift g.smooth.2 z x]
  exact ⟨hp.trans (mul_le_mul_of_nonneg_left (rho_mono (abs_nonneg _) (wrap_dist x z))
    (by positivity)),hp.trans ((mul_le_mul_of_nonneg_left (rho_bounds (abs_nonneg _) hd).2
      (by positivity)).trans_eq (mul_comm _ _))⟩

end DeGregorio.Boost

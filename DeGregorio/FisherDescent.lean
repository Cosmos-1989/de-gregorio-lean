module
public import DeGregorio.FisherTaylor

/-!
# When the Fisher density is large

The trial step of length G/(2B) in the direction of decreasing
absolute value must leave the sign arc if the density exceeds 4B.
Thus the large value can be charged to an endpoint.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio.SignArc
open Fisher
variable {f : ℝ → ℝ} {B l r x : ℝ} (a : SignArc f l r)
include a

theorem descent (h : Flux.Profile f B) (hx : x ∈ Ioo l r)
    (he : 4*B < density f x) :
    ∃ y, y ∉ Ioo l r ∧ 2*B*|y-x| = |deriv f x| := by
  have hb := h.pos
  have hn := a.interior x hx
  have hp : 0 < 2*B := by positivity
  let σ := Real.sign (f x)
  have hs : |σ| = 1 := by
    rcases sign_apply_eq_of_ne_zero _ hn with h|h <;> simp [σ,h]
  have hv : σ * f x = |f x| := by
    rcases hn.lt_or_gt with hv|hv
    · rw [show σ = -1 from sign_of_neg hv,abs_of_neg hv,neg_one_mul]
    rw [show σ = 1 from sign_of_pos hv,abs_of_pos hv,one_mul]
  let y := x - σ * deriv f x / (2*B)
  have hm : |y-x| = |deriv f x|/(2*B) := by
    unfold y
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_mul,hs,one_mul,abs_of_pos hp]
  refine ⟨y,?_,by rw [hm,mul_div_cancel₀ _ hp.ne']⟩
  intro hy
  have hy' : 0 ≤ σ * f y := by
    rw [show σ = Real.sign (f y) from (a.sign h.diff.continuous hx).symm.trans
      (a.sign h.diff.continuous hy)]
    exact sign_mul_nonneg _
  have hw := h.taylor x y
  rw [hm,← one_mul |f y - deriv f x * (y-x) - f x|,← hs,← abs_mul,div_pow,sq_abs] at hw
  have ht := (le_abs_self _).trans hw
  have hσ : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have hv' : σ * (f y - deriv f x * (y-x) - f x) =
      σ * f y + (deriv f x)^2/(2*B) - |f x| := by
    rw [← hv]
    unfold y
    field_simp
    linear_combination (deriv f x)^2 * hσ
  rw [hv'] at ht
  rw [density,lt_div_iff₀ (abs_pos.mpr hn)] at he
  field_simp at ht
  linarith only [he,ht,mul_nonneg hb.le hy']

theorem close_endpoint (h : Flux.Profile f B) (hx : x ∈ Ioo l r)
    (he : 4*B < density f x) :
    2*B*(x-l) ≤ |deriv f x| ∨ 2*B*(r-x) ≤ |deriv f x| := by
  obtain ⟨y,hy,hv⟩ := a.descent h hx he
  have hp := mul_nonneg two_pos.le h.pos.le
  rw [← hv]
  rcases le_or_gt y l with hl|hl
  · left
    exact mul_le_mul_of_nonneg_left (by linarith [neg_le_abs (y-x)]) hp
  have hr : r ≤ y := le_of_not_gt fun hr => hy ⟨hl,hr⟩
  exact Or.inr (mul_le_mul_of_nonneg_left (by linarith [le_abs_self (y-x)]) hp)

end DeGregorio.SignArc

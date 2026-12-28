module
public import DeGregorio.ShortPairs
public import DeGregorio.CoarseTrigger

/-! # Opposite-sign pairs with one bounded endpoint -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def clipped (W a b : ℝ) := min (max (-a*b) 0) (|a| * W)

def hit (W : ℝ) (f : ℝ → ℝ) (r x : ℝ) := clipped W (f x) (f (x+r))

theorem clipped_nn {W : ℝ} (hw : 0 ≤ W) (a b : ℝ) : 0 ≤ clipped W a b :=
  le_min (le_max_right ..) (mul_nonneg (abs_nonneg _) hw)

theorem clipped_le (W a b : ℝ) : clipped W a b ≤ |a| * min |b| W := by
  rw [mul_min_of_nonneg _ _ (abs_nonneg a)]
  exact min_le_min (max_le (by simpa only [abs_mul,abs_neg] using le_abs_self (-a*b))
    (by positivity)) le_rfl

variable {f : ℝ → ℝ} {a b c B S W Y x y r : ℝ}

theorem hit_cont (hf : Continuous f) (W r : ℝ) : Continuous (hit W f r) := by
  unfold hit clipped
  fun_prop

theorem hit_periodic (hp : Function.Periodic f (2*π)) (W r : ℝ) :
    Function.Periodic (hit W f r) (2*π) := by
  intro x
  rw [hit,hit,hp,add_right_comm x (2*π),hp]

theorem across (h : Control f B c S) (p : SignArc f a b) (hx : x ∈ Ioo a b)
    (hh : 0 < clipped W (f x) (f y)) :
    y ≤ a ∨ b ≤ y := by
  by_contra! he
  have hu : Real.sign (f x) = Real.sign (f y) := by
    rcases le_total x y with he' | he'
    · exact p.same_sign h.smooth.1.continuous hx he he'
    exact (p.same_sign h.smooth.1.continuous he hx he').symm
  have hn : 0 < -(f x)*f y := by
    have hv := hh.trans_le (min_le_left _ _)
    exact (lt_max_iff.mp hv).resolve_right (lt_irrefl _)
  rcases lt_or_gt_of_ne (p.interior _ hx) with he'|he'
  · rw [sign_of_neg he',sign_of_pos (pos_of_mul_pos_right hn (neg_pos.mpr he').le)] at hu
    norm_num at hu
  rw [sign_of_pos he',sign_of_neg (neg_of_mul_pos_right hn (neg_nonpos.mpr he'.le))] at hu
  norm_num at hu

theorem boundary (h : Control f B c S) (p : SignArc f a b) (hx : x ∈ Ioo a b)
    (hh : 0 < clipped W (f x) (f y)) (hy : |y-x| ≤ r) :
    (x ≤ a+r ∨ b-r ≤ x) ∧ |f x| ≤ r*arcPrice f B a b ∧
      |f y| ≤ r*(budget f B c+4*S) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hy
  have ht := h.price_nonneg p
  have hp := add_nonneg h.nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.S_nonneg)
  rcases across h p hx hh with ha|hb
  · refine ⟨Or.inl (by linarith),?_,(h.linear p.left y).1.trans
      (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.1]⟩) hp)⟩
    exact (h.arc_growth p le_rfl hx.2.le (left_mem_Icc.mpr hx.1.le) p.left
      (right_mem_Icc.mpr hx.1.le)).trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  refine ⟨Or.inr (by linarith),?_,(h.linear p.right y).1.trans
    (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.2]⟩) hp)⟩
  exact (h.arc_growth p hx.1.le le_rfl (right_mem_Icc.mpr hx.2.le) p.right
    (left_mem_Icc.mpr hx.2.le)).trans (mul_le_mul_of_nonneg_right (by linarith) ht)

end DeGregorio.Crossing

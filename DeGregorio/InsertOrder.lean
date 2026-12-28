module
public import DeGregorio.InsertBand

/-! # No short ordered pairs on the support of an update -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {f : ℝ → ℝ} {z l x y : ℝ}

theorem Gap.local_order (g : Gap f z l)
    (hcap : 32*l < 4) (hx : |x-z| ≤ 32*l) (hy : |y-z| ≤ 32*l) (h : x ≤ y) (hd : y-x ≤ l)
    (hp : 0 < insertAt f z l x) (hn : insertAt f z l y < 0) : False := by
  have hl := g.pos
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp hy
  have h₃ (a : ℝ) (ha : |a-z| ≤ 32*l) (hr : 2*l ≤ |a-z|) :
      insertAt f z l a = f a * keep z l a := by
    have hm : |a-z| < 4 := by linarith only [ha,hcap]
    rw [g.chart hm,raw,cut_zero hl hr,mul_zero,add_zero]
  by_cases hc : |x-z| ≤ 3*l ∨ |y-z| ≤ 3*l
  · have hh : |x-z| ≤ 4*l ∧ |y-z| ≤ 4*l := by
      simp only [abs_le] at hc ⊢
      rcases hc with h'|h' <;> constructor <;> constructor <;> linarith [h'.1,h'.2]
    rw [g.inside hh.1] at hp
    rw [g.inside hh.2] at hn
    have ht := pos_of_mul_pos_left hp (cut_mem _ _ _).1
    exact (not_lt.mpr (mul_nonneg (by linarith : 0 ≤ y-z) (cut_mem _ _ _).1)) hn
  push Not at hc
  rw [h₃ x hx (by linarith only [hc.1,hl])] at hp
  rw [h₃ y hy (by linarith only [hc.2,hl])] at hn
  have hx' := pos_of_mul_pos_left hp (keep_mem _ _ _).1
  have hy' : f y ≤ 0 := le_of_not_gt
    (fun ht => (not_lt.mpr (mul_nonneg ht.le (keep_mem _ _ _).1)) hn)
  obtain ⟨c,hc',he⟩ := intermediate_value_Icc' h g.data.1.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (f y) (f x) from ⟨hy',hx'.le⟩)
  have h₄ := g.isolated c (abs_le.mpr
    ⟨by linarith only [h₁.1,hc'.1],by linarith only [h₂.2,hc'.2]⟩) he
  have h₅ : |x-z| ≤ 3*l := abs_le.mpr
    ⟨by linarith only [hc'.2,h₄,hd,hl],by linarith only [hc'.1,h₄,hl]⟩
  exact hc.1.not_ge h₅

variable {w u X : Field} {T : ℝ} {v : ℝ → ℝ}

theorem Needle.close_pair (n : Needle w u X T z l v) (hcap : 32*l < 4)
    (h : x ≤ y) (hd : X T y-X T x ≤ dx X T z*l/2)
    (hh : |x-z| ≤ 16*l ∨ |y-z| ≤ 16*l)
    (hp : 0 < v (X T x)) (hn : v (X T y) < 0) : False := by
  have hl := n.gap.pos
  have he : y-x ≤ l := by
    by_contra! hc
    rcases hh with ha|ha
    · have hs := n.flow.increasing (by linarith only [hc] : x+l < y)
      have hv := (n.band.separation n.flow
        (show |x+l-z| ≤ 32*l by
          rw [abs_le]; constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2])
        (by linarith only [ha,hl] : |x-z| ≤ 32*l)).1
      rw [add_sub_cancel_left,abs_of_pos hl,abs_of_nonneg (sub_nonneg.mpr
        (n.flow.increasing.monotone (le_add_of_nonneg_right hl.le)))] at hv
      linarith only [hs,hd,hv]
    have hs := n.flow.increasing (by linarith only [hc] : x < y-l)
    have hv := (n.band.separation n.flow (by linarith only [ha,hl] : |y-z| ≤ 32*l)
      (show |y-l-z| ≤ 32*l by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2])).1
    rw [sub_sub_cancel,abs_of_pos hl,abs_of_nonneg (sub_nonneg.mpr
      (n.flow.increasing.monotone (sub_le_self y hl.le)))] at hv
    linarith only [hs,hd,hv]
  have hu : |x-z| ≤ 32*l ∧ |y-z| ≤ 32*l := by
    simp only [abs_le] at hh ⊢
    rcases hh with ht|ht <;> constructor <;> constructor <;> linarith [ht.1,ht.2]
  rw [n.carry.law] at hp hn
  exact n.gap.local_order hcap hu.1 hu.2 h he
    (pos_of_mul_pos_left hp (n.flow.jac_pos _).le)
    (lt_of_not_ge (fun ht => hn.not_ge (mul_nonneg ht (n.flow.jac_pos _).le)))

end DeGregorio.Material

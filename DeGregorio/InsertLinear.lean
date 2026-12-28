module
public import DeGregorio.InsertOrder
public import DeGregorio.GainEnergy

/-! # Linear control and one-sided increments after a halving -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


variable {w u X : Field} {v f : ℝ → ℝ} {T z l x y M B : ℝ}

theorem wrap_dist (x z : ℝ) : |wrap z x-z| ≤ |x-z| := by
  rcases lt_or_ge |x-z| π with h|h
  · rw [wrap_eq h]
  exact (wrap_info z x).1.trans h

theorem Gap.off_core (g : Gap f z l) (hx : 2*l ≤ |x-z|) (hh : |x-z| < 4) :
    |insertAt f z l x| ≤ |f x| := by
  rw [g.chart hh,raw,cut_zero g.pos hx,mul_zero,add_zero,abs_mul,
    abs_of_nonneg (keep_mem z l x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (keep_mem _ _ _).2

theorem gain_shrinks {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (he : v x = f x * a) :
    gain f v x = 0 := by
  refine le_antisymm (max_le le_rfl (max_le ?_ ?_)) (gain_nonneg ..)
  · rw [sub_nonpos,he]
    exact max_le ((mul_le_mul_of_nonneg_right (le_max_left (f x) 0) ha.1).trans
      (mul_le_of_le_one_right (le_max_right ..) ha.2)) (le_max_right ..)
  rw [sub_nonpos,he,← neg_mul]
  exact max_le ((mul_le_mul_of_nonneg_right (le_max_left (-f x) 0) ha.1).trans
    (mul_le_of_le_one_right (le_max_right ..) ha.2)) (le_max_right ..)

namespace Needle
variable (n : Needle w u X T z l v)
include n

theorem amplitude (hy : |y-z| ≤ 2*l) :
    |v (X T y)| ≤ 4 * |X T y-X T z| ∧ |v (X T y)| ≤ 4*(dx X T z*l) := by
  have hl := n.gap.pos
  have hi : |y-z| ≤ 32*l := by linarith
  have h₁ := (n.band.bound T (right_mem_Icc.mpr n.flow.time) y hi).2
  have h₂ := (n.band.image n.flow hi).1
  rw [n.carry.law,n.gap.inside (by linarith only [hl,hy]),abs_mul,abs_mul,
    abs_of_nonneg (cut_mem z l y).1,abs_of_pos (n.flow.jac_pos _)]
  have hs := mul_le_mul (mul_le_of_le_one_right (abs_nonneg (y-z))
    (cut_mem z l y).2) h₁ (n.flow.jac_pos _).le (abs_nonneg _)
  constructor
  · linarith only [hs,h₂]
  linarith only [hs,mul_le_mul_of_nonneg_left hy (n.flow.jac_pos z).le]

theorem off_core (hy : 2*l ≤ |y-z|) (hh : |y-z| < 4) :
    |v (X T y)| ≤ |w T (X T y)| := by
  rw [n.carry.law,n.flow.advect,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (n.gap.off_core hy hh) (abs_nonneg _)

theorem linear (hm : 4 ≤ M) (hc : ∀ x, |w T x| ≤ M*|x-X T z|) (x : ℝ) :
    |v x| ≤ M*|x-X T z| := by
  suffices ∀ a, |a-X T z| ≤ π → |v a| ≤ M*|a-X T z| by
    rw [← shift n.carry.final.2 (X T z) x]
    exact (this _ (wrap_info (X T z) x).1).trans
      (mul_le_mul_of_nonneg_left (wrap_dist ..) (by linarith))
  intro a ha
  by_cases he : v a = w T a
  · rw [he]
    exact hc a
  obtain ⟨y,rfl⟩ := n.flow.onto a
  have hs := (n.region ha he).1
  rcases le_total |y-z| (2*l) with hy|hy
  · exact (n.amplitude hy).1.trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))
  exact (n.off_core hy (by linarith only [hs,n.gap.small])).trans (hc _)

theorem increase {H : ℝ} (p : Profile (w 0) B)
    (hH : 4096*B*l ≤ H) (hy : |y-z| ≤ 16*l)
    (hc : |y-z| ≤ 2*l → gain f v (X T y) ≤ H*(dx X T z*l)) :
    gain f v (X T y) ≤ H*(dx X T z*l) := by
  rcases le_total |y-z| (2*l) with he|he
  · exact hc he
  have hl := n.gap.pos
  have hB := p.pos
  have h₁ := n.off_core he (by linarith only [hy,n.gap.small])
  have hh : |y-z| ≤ 32*l := by linarith only [hy,hl]
  have h₂ : |X T y-X T z| ≤ 32*(dx X T z*l) := by
    linarith only [(n.band.image n.flow hh).2,mul_le_mul_of_nonneg_left hy (n.flow.jac_pos z).le]
  refine (gain_le ..).trans (h₁.trans ((n.local_weak p hh).trans ?_))
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 128*B*l by positivity),
    mul_le_mul_of_nonneg_right hH n.pos.le]

theorem core_decrease (m : Needle w u X T z (2*l) f) (hy : |y-z| ≤ 2*l) :
    gain f v (X T y) = 0 := by
  apply gain_shrinks (cut_mem z l y)
  rw [m.carry.law,n.carry.law,m.gap.center hy,n.gap.inside (by linarith only [hy,n.gap.pos])]
  ring

end Needle
end DeGregorio.Material

module
public import DeGregorio.NearestCopy

/-! # The off-diagonal inverse cube bound, including copies across the cut -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment Mixed


namespace Division
variable {ι : Type*} {d : Division ι} {f : ℝ → ℝ} {i j : ι} {ε y A R B : ℝ}
    {G : ℝ × ℝ → ℝ} (h : d.Separation f G A) (hp : Function.Periodic f (2*π))
    (he : direction ε)

include h hp he

theorem Separation.pair (hne : i ≠ j) (hc : d.Copy j y)
    (hd : |d.mid i-y| = d.distance i j) (p : ℝ × ℝ) :
    tensor (d.ray f ε i) (d.ray f ε j) (cubic (d.distance i j)) p ≤
      G (rectangle (d.mid i) ε y ε p) := by
  rw [tensor,cubic,← hd,mul_one_div]
  by_cases hr : d.ray f ε i p.1 = 0
  · rw [hr,zero_mul,zero_div]; exact h.nn _
  by_cases hs : d.ray f ε j p.2 = 0
  · rw [hs,mul_zero,zero_div]; exact h.nn _
  have hl := d.copy_outside hne he hc hs
  have hu := d.copy_near i he hc hs
  have hv := h.source he hr hl hu
  rw [d.copy_value hp hc hs,max_eq_left (h.fits.nonneg he _ _)] at hv
  have ht := place_distance (x:=d.mid i) (y:=y) he (d.ray_ne hr).1.le (d.ray_ne hs).1.le
  have hd' := abs_pos.mpr (sub_ne_zero.mpr (show place (d.mid i) ε p.1 ≠ place y ε p.2 from
    fun e => hl (e ▸ d.point he hr)))
  exact (div_le_div_of_nonneg_left (mul_nonneg (h.fits.nonneg he _ _) (h.fits.nonneg he _ _))
    (pow_pos hd' 3) (pow_le_pow_left₀ hd'.le ht 3)).trans hv

theorem Separation.inverse_cube (hne : i ≠ j)
    (hi : Admissible (3/2) (d.ray f ε i)) (hj : Admissible (3/2) (d.ray f ε j)) :
    Mixed.physical (d.ray f ε i) (d.ray f ε j) (cubic (d.distance i j)) ≤ A := by
  obtain ⟨y,hc,hd⟩ := d.closest i j
  obtain ⟨h₁,h₂⟩ := h.translated_bound (d.mid i) y he he
  have hh := (cubic_kernel ((abs_nonneg _).trans hd.le)).integral hi hj
  exact (integral_mono hh h₁ (h.pair hp he hne hc hd)).trans h₂

theorem Separation.family (hf : ∀ i, Scale.Compact (d.ray f ε i) R B (8*π)) :
    Scale.Family d.center (d.ray f ε) R B A (8*π) := by
  have hv : 0 < 8*π := by positivity
  exact ⟨fun i => (hf i).bounds hv,fun i => (hf i).profile hv,
    fun i => (hf i).2.2.1,fun i j hn =>
      h.inverse_cube hp he hn ((hf i).profile hv) ((hf j).profile hv)⟩

end Division
end DeGregorio.Local

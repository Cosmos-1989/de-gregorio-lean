module
public import DeGregorio.OmittedStrain

/-! # The discarded source retains the modulus of the original field -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Material Moment Line


variable {f : ℝ → ℝ} {c S K₀ K₁ W Y ε : ℝ} {E : Set ℝ}

theorem squared_slope (k : LevelBounds f c S K₀ K₁) :
    Energy.mass (deriv f) ≤ 8*(level f c K₀ K₁)^2 := by
  have h := k.data
  have hi := h.local_energy (left_mem_Icc.mpr (le_add_of_nonneg_right (a:=c) two_pi_pos.le))
    h.root (by simp : c+2*π-c ≤ 2*π)
  have hp : Function.Periodic (fun x => (deriv f x)^2) (2*π) :=
    fun x => congrArg (fun y => y^2) (periodic_deriv h.smooth.2 x)
  rw [Fisher.energy,hp.intervalIntegral_add_eq c 0,zero_add,add_sub_cancel_left] at hi
  have hn := h.nonneg
  have hs := h.S_nonneg
  exact hi.trans (mul_le_mul (by linarith [pi_lt_four] : 2*π ≤ 8)
    (pow_le_pow_left₀ (by positivity) k.available 2) (sq_nonneg _) (by norm_num))

theorem discarded_half (p : Pattern f E) (k : LevelBounds f c S K₀ K₁)
    (hw : 1 ≤ W) (ho : ∀ x, |rest f E x| ≤ W) :
    Flux.Half (rest f E) (4*W*level f c K₀ K₁) := by
  let y := level f c K₀ K₁
  have hy : 1 ≤ y := k.one
  have hh := zero_lt_one.trans_le hy
  have hp := zero_lt_one.trans_le hw
  obtain ⟨_,ht⟩ := Flux.test_of_smooth p.smooth
  refine ⟨(masked_test p ht).2.cont,by change 0 ≤ 4*W*y; positivity,?_,?_⟩
  · intro x
    exact (ho x).trans ((le_mul_of_one_le_left hp.le (by norm_num : (1:ℝ) ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) hy))
  have hm : Monotone (fun r => 4*y*√r) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by positivity)
  have hd : Modulus f (fun r => 4*y*√r) := half_power p.smooth hh.le (squared_slope k)
  intro x x' _
  exact ((masked_modulus hm hd E).2 x x').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hw) hh.le) (sqrt_nonneg _))

theorem discarded_strain (p : Pattern f E) (k : LevelBounds f c S K₀ K₁)
    (hw : 1 ≤ W) (ho : ∀ x, |rest f E x| ≤ W) (he : direction ε) (z : ℝ) :
    Limited (transform (oriented ε (rest f E) z)) W (level f c K₀ K₁) := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth p.smooth
  exact limit_strain (turned_test he (masked_test p ht).2 z) hw k.one
    (turned_half he (discarded_half p k hw ho) z)
    (fun x => (oriented_abs he _ _ _).trans_le (ho _))

end DeGregorio.Local

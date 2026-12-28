module
public import DeGregorio.TipTransport
public import DeGregorio.FineBand

/-! # Transport of downward tips through arbitrary changes of strain sign -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

def reach (b s d : ℝ) := b * min 1 s * d

variable {w u X : Field} {T z R b s B : ℝ} {f v : ℝ → ℝ}

theorem reach_pos (hb : 0 < b) (hs : 0 < s) (hd : 0 < T) : 0 < reach b s T :=
  mul_pos (mul_pos hb (lt_min one_pos hs)) hd

theorem reach_le (hb : 0 < b) (hs : 0 < s) (hd : T ≤ 1) : reach b s T ≤ b :=
  (mul_le_of_le_one_right (mul_pos hb (lt_min one_pos hs)).le hd).trans
    (mul_le_of_le_one_right hb.le (min_le_left _ _))

theorem fine_tip (h : RegularFlow w u X T) (ht : T ≤ 1)
    (m : Modulus u X T z R) (k : Fine R b)
    (hs : 0 < s) (hB : 0 ≤ B) (hb : 32*B*b ≤ 1)
    (hf : ∀ y, |y-z| ≤ 2*b → |f y+s*(y-z)| ≤ B*|y-z|^2)
    (hv : ∀ y, |y-z| ≤ 2*b → v (X T y) = f y * dx X T y) :
    Flux.Tip v (X T z) s (reach b s (contraction u X T z)) := by
  let d := contraction u X T z
  let ρ := reach b s d
  have hd : 0 < d := contraction_pos _ _ _ _
  have hp := k.pos
  have hm := lt_min one_pos hs
  have hρ : 0 < ρ := reach_pos hp hs hd
  refine ⟨hs,hρ,?_⟩
  intro r hr
  let τ := √r/√ρ
  have htau : τ ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sqrt_nonneg _) (sqrt_nonneg _),
    (div_le_one (sqrt_pos.mpr hρ)).mpr (sqrt_le_sqrt hr.2)⟩
  have hr' := hr.1
  have hj := h.jac_pos z
  let a := 2*r/dx X T z
  have ha : 0 < a := by unfold a; positivity
  have h₀ : dx X T z*a = 2*r := by unfold a; field_simp
  have he : r = b*min 1 s*d*τ^2 := by
    change r = ρ*(√r/√ρ)^2
    rw [div_pow,sq_sqrt hr'.le,sq_sqrt hρ.le]
    field_simp
  have he' (t : ℝ) (ht' : t ∈ Icc 0 T) : dx X t z*a ≤ 2*b*min 1 s*τ^2 := by
    apply le_of_mul_le_mul_right _ hd
    have hh : dx X t z*d ≤ dx X T z := contraction_past h z ht'
    linarith only [mul_le_mul_of_nonneg_right hh ha.le,h₀,he]
  have hu : a ≤ 2*b*min 1 s*τ^2 := by
    simpa only [h.initial_jets.1,one_mul] using he' 0 (left_mem_Icc.mpr h.time)
  have h₁ : a ≤ 2*b := hu.trans ((mul_le_of_le_one_right
    (mul_pos (mul_pos two_pos hp) hm).le (pow_le_one₀ htau.1 htau.2)).trans
      (mul_le_of_le_one_right (mul_pos two_pos hp).le (min_le_left _ _)))
  obtain ⟨band,hc⟩ := fine_band h ht m k htau ha.le (fun t ht' =>
    (he' t ht').trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_pos two_pos hp).le (min_le_left _ _)) (sq_nonneg τ)))
  refine transport_error h band h₀.ge hs htau.1 hc ?_ (fun y hy => hv y (hy.trans h₁))
  intro y hy
  refine (hf y (hy.trans h₁)).trans ?_
  rw [sq,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₂ := mul_le_mul (min_le_right 1 s) (show τ^2 ≤ τ by nlinarith [htau.1,htau.2]) (sq_nonneg _) hs.le
  have h₃ := mul_le_mul hb h₂ (mul_nonneg hm.le (sq_nonneg _)) zero_le_one
  linarith only [h₃,mul_le_mul_of_nonneg_left (hy.trans hu) hB]

end DeGregorio.Material

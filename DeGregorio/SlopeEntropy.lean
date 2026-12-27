module
public import DeGregorio.SquareRootCharge

/-!
# Slope summability on bounded subsets of the lift

The summability estimates hold for arbitrary selections of roots.
Only countably many of them can have nonzero weight.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped Classical ContDiff
namespace DeGregorio.Fisher

def weight (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :=
  if x ∈ S ∧ f x = 0 then |deriv f x| else 0

def entropy (s : ℝ) := s * (1 + |log s|)

theorem weight_nonneg (f : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : 0 ≤ weight f S x := by
  unfold weight
  split <;> positivity

theorem roots_outside {f : ℝ → ℝ} (hp : Function.Periodic f (2*π))
    {x : ℝ} (hx : f x = 0) (a b : ℝ) :
    ∃ l r, f l = 0 ∧ f r = 0 ∧ l < a ∧ b < r := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x (a-2*π)
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x (b+1)
  exact ⟨_,_,(hp.sub_zsmul_eq m).trans hx,(hp.sub_zsmul_eq n).trans hx,
    by linarith [hm.2],by linarith [hn.1]⟩

theorem sqrt_sum {f : ℝ → ℝ} (hf : SmoothDatum f) {S : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : S ⊆ Icc a b) :
    Summable (fun x => √(weight f S x)) := by
  by_cases hz : ∃ x, f x = 0
  · obtain ⟨x,hx⟩ := hz
    obtain ⟨l,r,hl,hr,ha,hb⟩ := roots_outside hf.2 hx a b
    apply summable_of_sum_le (fun x => sqrt_nonneg _)
      (c := slopeCost f * ((r-l)+(r-a)))
    intro T
    have he (y : ℝ) : √(weight f S y) =
        if y ∈ S ∧ f y = 0 then √|deriv f y| else 0 := by
      unfold weight
      split <;> simp
    simp_rw [he]
    rw [← Finset.sum_filter]
    apply charge hf _ hl hr ⟨ha.le,hab.trans hb.le⟩
    intro y hy
    have hv := (Finset.mem_filter.mp hy).2
    have hw := hs hv.1
    exact ⟨hv.2,⟨ha.trans_le hw.1,hw.2.trans_lt hb⟩,hw.1⟩
  push Not at hz
  simp [weight,hz]

theorem entropy_bound {s M : ℝ} (hs : 0 ≤ s) (hb : s ≤ M) :
    entropy s ≤ (3*M+3)*√s := by
  rcases hs.eq_or_lt with he|hp
  · subst s; simp [entropy]
  have hx := sqrt_pos.mpr hp
  have ht : |log (√s)| ≤ √s + (√s)⁻¹ := by
    have hi := log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [log_inv] at hi
    exact abs_le.mpr ⟨by linarith,by linarith [log_le_sub_one_of_pos hx,inv_pos.mpr hx]⟩
  rw [log_sqrt hs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  have ha : s ≤ (M+1)*√s := by
    have he : √s ≤ M+1 := by nlinarith only [sq_sqrt hs,hb,sq_nonneg (√s-1),hs]
    exact (sq_sqrt hs).symm.le.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right he hx.le)
  have he : s * (√s)⁻¹ = √s := by
    calc
      _ = (√s)^2 * (√s)⁻¹ := by rw [sq_sqrt hs]
      _ = √s := by field_simp
  have hv := mul_le_mul_of_nonneg_left ht hs
  rw [mul_add,he] at hv
  unfold entropy
  linarith only [hv,ha,mul_le_mul_of_nonneg_right hb hx.le]

theorem entropy_sum {f : ℝ → ℝ} (hf : SmoothDatum f) {S : Set ℝ} {a b : ℝ}
    (hab : a ≤ b) (hs : S ⊆ Icc a b) :
    Summable (fun x => entropy (weight f S x)) := by
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (weight_nonneg f S x) (by positivity))
    (fun x => entropy_bound (weight_nonneg f S x) ?_)
    ((sqrt_sum hf hab hs).mul_left (3*supNorm (deriv f)+3))
  have hh := supNorm_bound hf.derivative.1.continuous hf.derivative.2 x
  unfold weight
  split
  · exact hh
  exact (abs_nonneg _).trans hh

end DeGregorio.Fisher

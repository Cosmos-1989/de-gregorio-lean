module
public import DeGregorio.RadiusPreimage

/-! # The strict dyadic tests after all updates at the observation time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


/-- The larger levels that failed earlier are not reopened. -/
def below (X : Field) (T z cap r : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, dx X t z * r < cap ∧
    ∀ b, |b-z| ≤ 32*r → |log (dx X t b / dx X t z)| < log 2

variable {w u X : Field} {T h z cap r A : ℝ} (f : RegularFlow w u X T)
include f

theorem jac_before (hq : ∀ s ∈ Icc 0 T, 0 ≤ dx u s (X s z))
    {t : ℝ} (ht : t ∈ Icc 0 T) : dx X t z ≤ dx X T z := by
  have hc := f.final.hu.space_smooth.along f.final.smooth z
  rw [(f.shrink ht).jac_exp,f.jac_exp,exp_le_exp]
  apply intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 _ (hc.intervalIntegrable _ _)
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := T))] with t' ht'
  exact hq t' ⟨ht'.1.le,ht'.2⟩

theorem below_of_size (hq : ∀ s ∈ Icc 0 T, 0 ≤ dx u s (X s z))
    (hh : 0 < h) (hu : h ≤ cap)
    (hg : ∀ y, |X T y-X T z| ≤ h →
      (∫ s in (0:ℝ)..T, |dx u s (X s y)-dx u s (X s z)|) ≤ log (5/4))
    (hr : 0 ≤ r) (hd : dx X T z*r ≤ h/100) : below X T z cap r := by
  intro t ht
  refine ⟨(mul_le_mul_of_nonneg_right (jac_before f hq ht) hr).trans_lt
    (by linarith only [hd,hh,hu]),?_⟩
  intro b hb
  have hz := f.jac_pos z
  have he : |b-z| ≤ h/(2*dx X T z) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hd,hh,mul_le_mul_of_nonneg_right hb hz.le]
  have hx := (f.log_until z b ht).trans (hg b (preimage_half f hh hg he))
  rw [log_div ((f.shrink ht).jac_pos b).ne' ((f.shrink ht).jac_pos z).ne']
  exact hx.trans_lt (log_lt_log (by norm_num) (by norm_num))

theorem strict_radius (hq : ∀ s ∈ Icc 0 T, 0 ≤ dx u s (X s z))
    (hh : 0 < h) (hu : h ≤ cap) (ha : h / dx X T z ≤ A)
    (hg : ∀ y, |X T y-X T z| ≤ h →
      (∫ s in (0:ℝ)..T, |dx u s (X s y)-dx u s (X s z)|) ≤ log (5/4)) :
    ∃ n : ℕ, IsLeast {m : ℕ | below X T z cap (radius A m)} n ∧
      h/200 ≤ dx X T z * radius A n := by
  have hj := f.jac_pos z
  have hp := (div_pos hh hj).trans_le ha
  have hm (m : ℕ) (hd : dx X T z * radius A m ≤ h/100) :=
    below_of_size f hq hh hu hg (radius_pos hp m).le hd
  let S := {m : ℕ | below X T z cap (radius A m)}
  have hn : S.Nonempty := by
    obtain ⟨m,hl⟩ := pow_unbounded_of_one_lt (dx X T z*A/(h/100)) (show (1:ℝ)<2 by norm_num)
    refine ⟨m,hm m ?_⟩
    rw [radius,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (h/100)]
    exact ((div_lt_iff₀ (by positivity : 0 < h/100)).mp hl).le
  refine ⟨sInf S,⟨Nat.sInf_mem hn,fun _ h' => Nat.sInf_le h'⟩,?_⟩
  generalize he : sInf S = n
  cases n with
  | zero =>
    rw [radius,pow_zero,div_one]
    linarith only [hh,(div_le_iff₀ hj).mp ha]
  | succ n =>
    rw [radius_half]
    by_contra! he'
    have h₁ : n ∈ S := hm n (by linarith only [he'])
    have h₂ := Nat.sInf_le h₁
    rw [he] at h₂
    omega

end DeGregorio.Material

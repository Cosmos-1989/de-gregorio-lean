module
public import DeGregorio.BackwardStrain
public import DeGregorio.Before

/-! # The backward strain and its time integral on the restarted interval -/

@[expose] public section
open Set Real
namespace DeGregorio
open Flow Flat

theorem past_strain {m a b : ℝ} (Q : ℝ → ℝ) (hab : a ≤ b)
    (ht : b - a ≤ 1 / (100 * (1 + m ^ 2))) (hc : Continuous Q)
    (hd : ∀ t ∈ Icc a b, ∃ d, HasDerivAt Q d t ∧ d ≤ (Q t ^ 2 + m ^ 2) / 2)
    (hq : 2 < Q b) :
    (∀ v ∈ Icc a b, 1 < Q v ∧
      Q b / (1 + (b-v)*Q b/2) - m^2/2 * (b-v) ≤ Q v ∧
      Q b / (1 + (b-v)*Q b/2) / 2 ≤ Q v) ∧
    2 * log (1 + (b-a)*Q b/2) - m^2*(b-a)^2/4 ≤ ∫ t in a..b, Q t := by
  have h : RiccatiUpper Q m a b := hd
  have hp (t : ℝ) (hs : t ∈ Icc a b) : 1 < Q t :=
    (h.restrict hs.1 le_rfl).past_one hs.2 hc
      ((sub_le_sub (le_refl b) hs.1).trans ht) hq
  refine ⟨?_, h.earlier_integral hab hc (fun t hs => (hp t hs).le)⟩
  intro t hs
  have he := (h.restrict hs.1 le_rfl).earlier hs.2 hc
    (fun _ hv => (hp _ (Icc_subset_Icc_left hs.1 hv)).le)
  refine ⟨hp t hs,he,?_⟩
  rw [le_div_iff₀ (by positivity)] at ht
  have hm := mul_le_mul_of_nonneg_right hs.1 (sq_nonneg m)
  unfold reference at he
  linarith only [hm, hp t hs, ht, hab, he]

namespace Before
variable {w u X : Field} {T : ℝ} (h : Before w u X T)
include h

theorem past {x s : ℝ} (ht : Short w T) (hs : s ∈ Ico 0 T)
    (hq : 2 < dx u s (X s x)) (v : ℝ) (hv : v ∈ Icc 0 s) :
    let q := along X (dx u) x
    let m := Fourier.mean (w 0)
    1 < q v ∧ q s / (1 + (s-v)*q s/2) - m^2/2*(s-v) ≤ q v ∧
      q s / (1 + (s-v)*q s/2) / 2 ≤ q v ∧
      2 * log (1 + (s-v)*q s/2) - m^2*(s-v)^2/4 ≤ ∫ t in v..s, q t := by
  obtain ⟨p⟩ := h.segment s hs
  have hm : s-v ≤ horizon (Fourier.mean (p.W 0)) :=
    (sub_le_self _ hv.1).trans (p.short hs.2.le ht).1
  have hc := p.regular.final.hu.space_smooth.along p.regular.final.smooth x
  have eq (t : ℝ) (h' : t ∈ Icc 0 s) :
      along p.Y (dx p.U) x t = along X (dx u) x t := by
    rw [along, dx, p.hx t h', p.hu t h']
    rfl
  have hd := (p.regular.upper x).restrict hv.1 le_rfl
  have ef := eq s (right_mem_Icc.mpr hs.1)
  obtain ⟨he,hi⟩ := past_strain _ hv.2 hm hc hd (by rw [ef]; exact hq)
  obtain ⟨h₁,h₂,h₃⟩ := he v (left_mem_Icc.mpr hv.2)
  have intEq : (∫ t in v..s, along p.Y (dx p.U) x t) = ∫ t in v..s, along X (dx u) x t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hv.2]
    exact fun _ h' => eq _ (Icc_subset_Icc_left hv.1 h')
  rw [intEq] at hi
  simp only [eq v hv, ef, p.w₀] at h₁ h₂ h₃ hi
  exact ⟨h₁,h₂,h₃,hi⟩

end Before
end DeGregorio

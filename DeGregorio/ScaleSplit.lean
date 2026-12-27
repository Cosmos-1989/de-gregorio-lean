module
public import DeGregorio.ThinEnvelope
public import DeGregorio.OffDiagonal
public import DeGregorio.RayDensities

/-!
# Separating the comparable radii

If neither radius is short then τ(r+s+h) is at most twice
either radius. One inverse cube therefore suffices on the
comparable region. The two remaining regions pay independent
copies of the integrated envelope.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Scale
open Mixed Ray

variable {f g : ℝ → ℝ} {R B τ h a T r s : ℝ}

theorem balanced (ht : 0 < τ) (hu : τ ≤ 1) (hh : 0 ≤ h)
    (hr : 0 < r) (hs : 0 < s) (hl : τ*(s+h) ≤ r) (hk : τ*(r+h) ≤ s) :
    1 / (r*s*(r+s+h)) ≤ 4/τ^2 * (1/(r+s+h)^3) := by
  have he : τ*(r+s+h) ≤ 2*r := by nlinarith only [hl,mul_le_mul_of_nonneg_right hu hr.le]
  have hj : τ*(r+s+h) ≤ 2*s := by nlinarith only [hk,mul_le_mul_of_nonneg_right hu hs.le]
  have ha := mul_le_mul he hj (by positivity) (by positivity)
  field_simp
  linarith only [ha]

theorem short_point (hf : Density f R B) (hg : Density g R B)
    (hh : 0 ≤ h) (hr : 0 < r) (hs : 0 < s) (hl : r ≤ τ*(s+h)) :
    f r * g s / (r*s*(r+s+h)) ≤ thin f g τ h (r,s) := by
  have hm := hf.pos r hr
  have hn := hg.pos s hs
  simp only [thin,indicator_of_mem (show r ∈ Ioc 0 (τ*(s+h)) from ⟨hr,hl⟩)]
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ f r * g s)
    (by positivity : 0 < r*s*(s+h)) (mul_le_mul_of_nonneg_left (by linarith : s+h ≤ r+s+h)
      (by positivity : 0 ≤ r*s))).trans_eq ?_
  field_simp

theorem split_point (hf : Density f R B) (hg : Density g R B)
    (ht : 0 < τ) (hu : τ ≤ 1) (hh : 0 ≤ h) (hr : 0 < r) (hs : 0 < s) :
    f r * g s / (r*s*(r+s+h)) ≤ 4/τ^2 * tensor f g (cubic h) (r,s) +
      thin f g τ h (r,s) + thin g f τ h (s,r) := by
  have hm := hf.pos r hr
  have hn := hg.pos s hs
  have hc : 0 ≤ 4/τ^2 * tensor f g (cubic h) (r,s) := by
    simp only [tensor,cubic]
    positivity
  have hl := thin_pos (τ := τ) hf hg hh hr hs
  have hk := thin_pos (τ := τ) hg hf hh hs hr
  rcases le_total r (τ*(s+h)) with ha|ha
  · linarith only [hc,hk,short_point hf hg hh hr hs ha]
  rcases le_total s (τ*(r+h)) with hb|hb
  · have he := short_point hg hf hh hs hr hb
    rw [mul_comm (g s),mul_comm s r,add_comm s r] at he
    linarith only [hc,hl,he]
  refine le_trans ?_ ((le_add_of_nonneg_right hl).trans (le_add_of_nonneg_right hk))
  simp only [tensor,cubic]
  have he := mul_le_mul_of_nonneg_left (balanced ht hu hh hr hs ha hb) (mul_nonneg hm hn)
  linear_combination he

theorem split_bound (hf : Density f R B) (hg : Density g R B)
    (af : Admissible (3/2) f) (ag : Admissible (3/2) g)
    (ht : 0 < τ) (hu : τ ≤ 1) (hh : 0 ≤ h) (ha : 0 < a) (haT : a ≤ T)
    (cf : ∀ t, T < t → f t = 0) (cg : ∀ t, T < t → g t = 0) :
    off f g h ≤ 4/τ^2 * Mixed.physical f g (cubic h) + 2 * Scale.remainder R B τ a T := by
  obtain ⟨hi,he⟩ := thin_cost hf hg ht hh ha haT cg
  obtain ⟨hj,hk⟩ := thin_cost hg hf ht hh ha haT cf
  have hc := (cubic_kernel hh).integral af ag
  have ho := (off_integral hh af ag).1
  have hb := integral_mono_ae ho (((hc.const_mul (4/τ^2)).add hi).add hj.swap)
    (by
      filter_upwards [quadrant_regular] with p hp
      exact split_point hf hg ht hu hh hp.1 hp.2.1)
  rw [integral_add' ((hc.const_mul _).add hi) hj.swap,integral_add' (hc.const_mul _) hi,
    integral_const_mul,integral_prod _ ho] at hb
  have hv : (∫ p, (thin g f τ h ∘ Prod.swap) p ∂quadrant) = ∫ p, thin g f τ h p ∂quadrant :=
    integral_prod_swap _
  rw [hv] at hb
  unfold off Mixed.physical
  unfold quadrant ray at hb he hk ⊢
  linarith only [hb,he,hk]

end DeGregorio.Scale

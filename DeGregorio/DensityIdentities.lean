module
public import DeGregorio.RayDensities

/-!
# Symmetric quadratic identities in the original variables

The first kernel is written before the inversion of the ray.
The second is the kernel on the two positive factors of an
ordered interaction. Every double integral is absolutely convergent.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

theorem one_identity {n : ℝ → ℝ} (h : Admissible (3/2) n) :
    Integrable (physical n oneKernel) quadrant ∧
    (∫ z, physical n oneKernel z ∂quadrant) = -(D (profile (3/2) n)).toReal := by
  have h₁ : index 1 = 3/2 := by norm_num [index]
  have hh := first_correction.physical_identity (n := n) (by rwa [h₁])
  rw [h₁] at hh
  norm_num at hh
  exact physical_transfer (fun _ _ hr hs _ => one_eq hr hs) hh

theorem pair_identity {n : ℝ → ℝ} (h : Admissible (5/2) n) :
    Integrable (physical n pairKernel) quadrant ∧
    (∫ z, physical n pairKernel z ∂quadrant) = -2 * (D (profile (5/2) n)).toReal := by
  have h₂ : index 2 = 5/2 := by norm_num [index]
  have hh := second_correction.physical_identity (n := n) (by rwa [h₂])
  rw [h₂] at hh
  norm_num at hh
  rw [neg_mul]
  exact physical_transfer (fun _ _ hr hs he => pair_eq hr hs he) hh

theorem one_quadratic (n : ℝ → ℝ) {R M : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (hb : ∀ x, 0 ≤ x → |n x| ≤ M*x) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let W := fun z : ℝ × ℝ =>
      let r := z.1
      let s := z.2
      n r * n s * ((r+s)/(r^2*s^2) + log (|r-s|/s)/r^3 + log (|r-s|/r)/s^3)
    D (profile (3/2) n) ≠ ⊤ ∧ Integrable W μ ∧
      (∫ z, W z ∂μ) = -(D (profile (3/2) n)).toReal := by
  have h := compact_profile hn hR hz hb
  exact ⟨h.finite,one_identity h⟩

theorem pair_quadratic (n : ℝ → ℝ) {d M : ℝ} (hn : Continuous n)
    (hd : 0 < d) (hz : ∀ x ∈ Icc 0 d, n x = 0) (hb : ∀ x, |n x| ≤ M) :
    let μ := (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))
    let W := fun z : ℝ × ℝ =>
      let r := z.1
      let s := z.2
      n r * n s * ((1/r^4-1/s^4)/(s-r) + 1/r^4/s + 1/s^4/r -
        2/r^5 * log (s/|r-s|) - 2/s^5 * log (r/|r-s|))
    D (profile (5/2) n) ≠ ⊤ ∧ Integrable W μ ∧
      (∫ z, W z ∂μ) = -2 * (D (profile (5/2) n)).toReal := by
  have h := gap_profile hn hd hz hb
  exact ⟨h.finite,pair_identity h⟩

end DeGregorio.Ray

module
public import DeGregorio.RayDiagonal

/-!
# Symmetric finite part in physical coordinates

Polarizing after the deletion gives two copies of exactly the same
row. Its finite remainder tends to zero in the integral. This proves
the negative sign and the normalization for the common kernel.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

def bilinear (F : ℝ → ℝ) (a : ℝ) (z : ℝ × ℝ) := 2 * F z.1 * F z.2 * cut a z

theorem polarization (F : ℝ → ℝ) (a : ℝ) :
    bilinear F a = fun z => diag F a z + diag F a z.swap - differences F a z := by
  funext z
  simp only [bilinear,diag,cut_swap,Prod.fst_swap,differences]
  ring

theorem finite_cut {F : ℝ → ℝ} (hf : Measurable F) (hi : Integrable (fun t => F t^2))
    (hw : Integrable (weighted F)) (hd : D F ≠ ⊤) {a : ℝ} (ha : 0 < a) :
    Integrable (bilinear F a) plane ∧
    (∫ z, bilinear F a z ∂plane) - 4/a * (∫ t, weighted F t) =
      2 * (∫ t, remainder (exp t) a * F t^2) - ∫ z, differences F a z ∂plane := by
  have h := diag_integrable hf hi hw ha
  have h' : Integrable (fun z : ℝ × ℝ => diag F a z.swap) plane := h.swap
  have hh := diff_integrable hf hd a
  rw [polarization]
  refine ⟨(h.add h').sub hh, ?_⟩
  have hsum : Integrable (fun z => diag F a z + diag F a z.swap) plane := h.add h'
  rw [integral_sub hsum hh, integral_add h h', integral_prod_swap,
    diag_eq hf hi hw ha]
  ring

theorem ray_finite_part (F : ℝ → ℝ) (hf : Measurable F)
    (hi : Integrable (fun t => F t^2)) (hw : Integrable (fun t => exp t * F t^2))
    (hd : D F ≠ ⊤) :
    let B := fun a (z : ℝ × ℝ) => 2 * F z.1 * F z.2 *
      (if a < |exp z.1 - exp z.2| then k (z.1-z.2) else 0)
    let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
    (∀ a : ℝ, 0 < a → Integrable (B a) μ) ∧
      Tendsto (fun a => (∫ z, B a z ∂μ) - 4/a * ∫ t, exp t * F t^2)
        (𝓝[>] 0) (𝓝 (-(D F).toReal)) := by
  refine ⟨fun a ha => (finite_cut hf hi hw hd ha).1, ?_⟩
  have hl := ((remainder_integral hi).const_mul 2).sub (diff_limit hf hd)
  rw [mul_zero,zero_sub] at hl
  exact hl.congr' (eventually_mem_nhdsWithin.mono
    (fun _ ha => (finite_cut hf hi hw hd ha).2.symm))

theorem physical_row {r : ℝ} (hr : 0 < r) :
    let B := fun a => (∫ v in {v : ℝ | a < |r-exp v|}, k (log r - v)) - 2*r/a
    (∀ a : ℝ, 0 < a → IntegrableOn (fun v => k (log r - v)) {v | a < |r-exp v|} ∧
      B a = √(r*(r-a))/a + √(r*(r+a))/a - 2*r/a ∧ |B a| ≤ 2*min 1 (a/r)) ∧
    Tendsto B (𝓝[>] 0) (𝓝 0) := by
  intro B
  have he (a : ℝ) (ha : 0 < a) : B a = remainder r a := by
    unfold B remainder
    rw [(cutoff_integral hr ha).2]
  refine ⟨fun a ha => ⟨(cutoff_integral hr ha).1,he a ha,by
    rw [he a ha]; exact remainder_le hr ha⟩, ?_⟩
  exact (remainder_limit hr).congr' (eventually_mem_nhdsWithin.mono (fun _ ha => (he _ ha).symm))

end DeGregorio.Ray

module
public import DeGregorio.Circle
public import DeGregorio.LaplaceExchange

/-!
# Simultaneous comparison for integrable signed profiles

The input functions are logarithmic derivatives. The cost on the right
uses absolute values *after* the Laplace transform. Taking absolute values
before it would lose the diagonal estimate.
-/

@[expose] public section
open MeasureTheory Real Set Finset
namespace DeGregorio.Mixed

private noncomputable abbrev positiveAxis : Measure ℝ := volume.restrict (Ioi 0)

/-- The bilinear form at separation h in logarithmic coordinates. -/
noncomputable def rayForm (f g : ℝ → ℝ) (k h : ℝ) :=
  ∫ z : ℝ × ℝ, f z.1 * g z.2 * W (exp z.1) (exp z.2) h ^ k ∂plane

/-- The cost of two profiles with the same sign, using absolute amplitudes. -/
noncomputable def cost (f g : ℝ → ℝ) (k h ξ : ℝ) :=
  exp (-ξ * h) * |amplitude f k ξ| * |amplitude g k ξ| / (Gamma k * ξ)

theorem cost_integrable {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) {k h : ℝ} (hk : 0 < k) (hh : 0 ≤ h) :
    IntegrableOn (cost f g k h) (Ioi 0) := by
  refine (exchange mf mg hf hg hk hh).1.integrable.abs.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with ξ hξ
  have hξ' : 0 < ξ := hξ
  simp [cost, abs_div, abs_mul, abs_of_pos hξ', abs_of_pos (Gamma_pos_of_pos hk)]

/-- Each diagonal term returns to the original profile, with no loss. -/
theorem diagonal_exact {f : ℝ → ℝ} (mf : Measurable f)
    (hf : Integrable f) {k : ℝ} (hk : 0 < k) :
    (∫ ξ in Ioi (0 : ℝ), cost f f k 0 ξ) = rayForm f f k 0 := by
  unfold rayForm
  rw [(exchange mf mf hf hf hk le_rfl).2]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  simp [cost, ← sq]

theorem directed_nonneg {x y : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π)) :
    0 ≤ directed x y := by
  unfold directed
  split
  · exact sub_nonneg.mpr (by assumption)
  · linarith [hx.2, hy.1]

theorem dist_nonneg {x y : ℝ} (hx : x ∈ Icc 0 (2 * π)) (hy : y ∈ Icc 0 (2 * π)) :
    0 ≤ circleDist π x y :=
  le_min (abs_nonneg _) (sub_nonneg.mpr (abs_le.mpr
    ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩))

variable {ι : Type*} [Fintype ι]

private theorem finite_integral {A : ι → ι → ℝ → ℝ}
    (ha : ∀ i j, Integrable (A i j) positiveAxis) :
    Integrable (fun ξ => ∑ i, ∑ j, A i j ξ) positiveAxis ∧
    (∫ ξ, ∑ i, ∑ j, A i j ξ ∂positiveAxis) = ∑ i, ∑ j, ∫ ξ, A i j ξ ∂positiveAxis := by
  have hi i := integrable_finsetSum univ (fun j _ => ha i j)
  constructor
  · exact integrable_finsetSum univ (fun i _ => hi i)
  · rw [integral_finsetSum univ (fun i _ => hi i)]
    exact sum_congr rfl (fun i _ => integral_finsetSum univ (fun j _ => ha i j))

/-- An inequality for all directed pairs at once, integrated over frequency.
There is no multiplicity factor depending on the number of centers. -/
theorem profile_comparison {k : ℝ} (hk : 0 < k) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 (2 * π)) (f g : ι → ℝ → ℝ)
    (mf : ∀ i, Measurable (f i)) (mg : ∀ i, Measurable (g i))
    (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i)) :
    (∑ i, ∑ j, if directed (x i) (x j) < 1 then
        rayForm (f i) (g j) k (directed (x i) (x j)) else 0) ≤
      ((∑ i, ∑ j, ∫ ξ in Ioi (0 : ℝ), cost (f i) (f j) k (circleDist π (x i) (x j)) ξ) +
       (∑ i, ∑ j, ∫ ξ in Ioi (0 : ℝ), cost (g i) (g j) k (circleDist π (x i) (x j)) ξ)) / 2 := by
  let A := fun i j (ξ : ℝ) => if directed (x i) (x j) < 1 then
    exp (-ξ * directed (x i) (x j)) * amplitude (f i) k ξ * amplitude (g j) k ξ /
      (Gamma k * ξ) else 0
  let B := fun i j => cost (f i) (f j) k (circleDist π (x i) (x j))
  let D := fun i j => cost (g i) (g j) k (circleDist π (x i) (x j))
  have ha i j := exchange (mf i) (mg j) (hf i) (hg j) hk (directed_nonneg (hx i) (hx j))
  have hA : ∀ i j, Integrable (A i j) positiveAxis := by
    intro i j
    by_cases h : directed (x i) (x j) < 1
    · simp only [A, h, ↓reduceIte]
      exact (ha i j).1
    · simp only [A, h, ↓reduceIte]
      exact integrable_zero _ _ _
  have hB : ∀ i j, Integrable (B i j) positiveAxis := fun i j =>
    cost_integrable (mf i) (mf j) (hf i) (hf j) hk (dist_nonneg (hx i) (hx j))
  have hD : ∀ i j, Integrable (D i j) positiveAxis := fun i j =>
    cost_integrable (mg i) (mg j) (hg i) (hg j) hk (dist_nonneg (hx i) (hx j))
  obtain ⟨iA, eA⟩ := finite_integral hA
  obtain ⟨iB, eB⟩ := finite_integral hB
  obtain ⟨iD, eD⟩ := finite_integral hD
  have he : (∑ i, ∑ j, if directed (x i) (x j) < 1 then
      rayForm (f i) (g j) k (directed (x i) (x j)) else 0) =
      ∫ ξ, ∑ i, ∑ j, A i j ξ ∂positiveAxis := by
    rw [eA]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : directed (x i) (x j) < 1
    · simp only [A, h, ↓reduceIte]
      exact (ha i j).2
    · simp [A, h]
  rw [he]
  change _ ≤ ((∑ i, ∑ j, ∫ ξ, B i j ξ ∂positiveAxis) +
    (∑ i, ∑ j, ∫ ξ, D i j ξ ∂positiveAxis)) / 2
  rw [← eB, ← eD, ← integral_add iB iD, ← integral_div]
  apply integral_mono_ae iA ((iB.add iD).div_const 2)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with ξ hξ
  have hξ' : 0 < ξ := hξ
  have h := div_le_div_of_nonneg_right (simultaneous hξ'.le x hx
    (fun i => amplitude (f i) k ξ) (fun i => amplitude (g i) k ξ))
    (mul_pos (Gamma_pos_of_pos hk) hξ').le
  rw [div_right_comm, add_div] at h
  simpa only [Pi.add_apply, Finset.sum_div, ite_div, zero_div, A, B, D, cost] using h

end DeGregorio.Mixed

module
public import DeGregorio.FourierPressure
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Passing to the limit in the pressure estimates

All modes, including index zero, can be used in the infinite sums. The
zero index drops out of every pressure entry. Finite truncations use the
same cutoff on the two indices. The proof does not interchange two
conditionally convergent limits.
-/

@[expose] public section
open Finset Filter Topology
namespace DeGregorio.Pressure

theorem rectangles : Tendsto (fun s : Finset ℕ => s ×ˢ s) atTop atTop := by
  refine tendsto_atTop.mpr (fun t => eventually_atTop.mpr ?_)
  refine ⟨t.image Prod.fst ∪ t.image Prod.snd, fun s hs => ?_⟩
  intro z hz
  exact mem_product.mpr ⟨hs (mem_union_left _ (mem_image_of_mem _ hz)),
    hs (mem_union_right _ (mem_image_of_mem _ hz))⟩

theorem rect_limit {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun s : Finset ℕ => ∑ n ∈ s, ∑ m ∈ s, f (n,m)) atTop (𝓝 (∑' z, f z)) := by
  have h : Tendsto (fun s : Finset (ℕ × ℕ) => ∑ z ∈ s, f z) atTop (𝓝 (∑' z, f z)) :=
    hf.hasSum
  simpa only [Function.comp_def, sum_product] using h.comp rectangles

private theorem erase_zero (f : ℕ → ℝ) (s : Finset ℕ) (h : f 0 = 0) :
    ∑ i ∈ s.erase 0, f i = ∑ i ∈ s, f i := by
  by_cases hz : 0 ∈ s
  · simpa only [h, add_zero] using sum_erase_add s f hz
  · rw [erase_eq_of_notMem hz]

private theorem erase_pair (f : ℕ → ℕ → ℝ) (s : Finset ℕ)
    (ha : ∀ i, f i 0 = 0) (hb : ∀ j, f 0 j = 0) :
    (∑ i ∈ s.erase 0, ∑ j ∈ s.erase 0, f i j) = ∑ i ∈ s, ∑ j ∈ s, f i j := by
  rw [erase_zero _ s (by simp [hb])]
  exact sum_congr rfl fun i _ => erase_zero _ s (ha i)

theorem all_modes (s : Finset ℕ) (a b : ℕ → ℝ) :
    0 ≤ value s a b ∧ strain s b ^ 2 / 3 ≤ curvature s a b ∧
    gradient s a b ^ 2 ≤ 2 / 3 * value s a b * curvature s a b := by
  have ht := spectral_curvature (s.erase 0) (fun n hn =>
    Nat.pos_of_ne_zero (mem_erase.mp hn).1) a b
  have ha : value (s.erase 0) a b = value s a b :=
    erase_pair (fun n m => valEntry n m (a n) (b n) (a m) (b m)) s
      (by simp [valEntry]) (by simp [valEntry])
  have hg : gradient (s.erase 0) a b = gradient s a b :=
    erase_pair (fun n m => dxEntry n m (a n) (b n) (a m) (b m)) s
      (by simp [dxEntry]) (by simp [dxEntry])
  have hc : curvature (s.erase 0) a b = curvature s a b :=
    erase_pair (fun n m => curvatureEntry n m (a n) (b n) (a m) (b m)) s
      (by simp [curvatureEntry]) (by simp [curvatureEntry])
  have hs : strain (s.erase 0) b = strain s b := by
    unfold strain
    rw [erase_zero _ s (by simp)]
  rwa [ha, hg, hc, hs] at ht

/-- Individual terms of P, Pₓ, Pₓₓ. -/
def P₀ (a b : ℕ → ℝ) (z : ℕ × ℕ) := valEntry z.1 z.2 (a z.1) (b z.1) (a z.2) (b z.2)
def P₁ (a b : ℕ → ℝ) (z : ℕ × ℕ) := dxEntry z.1 z.2 (a z.1) (b z.1) (a z.2) (b z.2)
def P₂ (a b : ℕ → ℝ) (z : ℕ × ℕ) := -((z.1 : ℝ) - z.2) ^ 2 * P₀ a b z

def moment (a : ℕ → ℝ) (n : ℕ) := (n : ℝ) ^ 2 * a n

theorem curvature_as_sum (s : Finset ℕ) (a b : ℕ → ℝ) :
    curvature s a b = (∑ i ∈ s, ∑ j ∈ s, P₂ a b (i,j)) +
      2 * ((∑ i ∈ s, moment a i) ^ 2 + (∑ i ∈ s, moment b i) ^ 2) := by
  have he (f : ℕ → ℝ) :
      (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [he (moment a), he (moment b), ← sum_add_distrib]
  simp only [curvature, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  unfold curvatureEntry P₂ P₀ valEntry moment
  dsimp only
  ring

/-- Pressure curvature for infinite Fourier tails under summability of the
individual series. Uniform coefficient bounds are treated separately. -/
theorem limit_curvature (a b : ℕ → ℝ)
    (h₀ : Summable (P₀ a b)) (h₁ : Summable (P₁ a b)) (h₂ : Summable (P₂ a b))
    (ha : Summable (moment a)) (hb : Summable (moment b))
    (hs : Summable (fun n : ℕ => n * b n)) :
    let P := ∑' z, P₀ a b z
    let X := ∑' z, P₁ a b z
    let q := -2 * ∑' n : ℕ, n * b n
    let L := (∑' z, P₂ a b z) + 2 * ((∑' i, moment a i) ^ 2 + (∑' i, moment b i) ^ 2)
    0 ≤ P ∧ q ^ 2 / 3 ≤ L ∧ X ^ 2 ≤ 2 / 3 * P * L := by
  have hv : Tendsto (fun s => value s a b) atTop (𝓝 (∑' z, P₀ a b z)) := rect_limit h₀
  have hg : Tendsto (fun s => gradient s a b) atTop (𝓝 (∑' z, P₁ a b z)) := rect_limit h₁
  have hm (f : ℕ → ℝ) (hf : Summable f) :
      Tendsto (fun s : Finset ℕ => ∑ i ∈ s, f i) atTop (𝓝 (∑' i, f i)) := hf.hasSum
  have hq : Tendsto (fun s => strain s b) atTop (𝓝 (-2 * ∑' n : ℕ, n * b n)) :=
    (hm _ hs).const_mul _
  have hL : Tendsto (fun s => curvature s a b) atTop
      (𝓝 ((∑' z, P₂ a b z) + 2 * ((∑' i, moment a i) ^ 2 + (∑' i, moment b i) ^ 2))) := by
    simp only [curvature_as_sum]
    exact (rect_limit h₂).add ((((hm _ ha).pow 2).add ((hm _ hb).pow 2)).const_mul 2)
  exact ⟨ge_of_tendsto hv (Eventually.of_forall fun s => (all_modes s a b).1),
    le_of_tendsto_of_tendsto ((hq.pow 2).div_const 3) hL
      (Eventually.of_forall fun s => (all_modes s a b).2.1),
    le_of_tendsto_of_tendsto (hg.pow 2) ((hv.const_mul (2/3)).mul hL)
      (Eventually.of_forall fun s => (all_modes s a b).2.2)⟩

end DeGregorio.Pressure

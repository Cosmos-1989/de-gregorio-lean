module
public import DeGregorio.ResponseCont

/-!
# The one-sided and ordered principal values

The deletion is symmetric in physical distance. No outer interval
grows with the inner cutoff. The limits are taken separately at
every positive outer radius, including zeros of the density.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

theorem one_pv (n : ℝ → ℝ) {R L : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (h₀ : n 0 = 0)
    (hL : 0 ≤ L) (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|) :
    let K := fun r s : ℝ => -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))
    let U := fun r a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    D (profile (3/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => n s * K r s) (U r a)) ∧
        Tendsto (fun a => ∫ s in U r a, n s * K r s) (𝓝[>] 0) (𝓝 (g r))) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -(D (profile (3/2) n)).toReal := by
  have hb (x : ℝ) (hx : 0 ≤ x) : |n x| ≤ L*x := by
    simpa only [h₀,sub_zero,abs_of_nonneg hx] using hl x 0 hx le_rfl
  have a := compact_profile hn hR hz hb
  have hu := compact_lip a hR hz hL hl
  have he : index 1 = 3/2 := by norm_num [index]
  rw [← he] at a hu ⊢
  refine ⟨a.finite,_,first_correction.principal_cont a hu.rows,
    fun _ hr => first_correction.inner a hu.rows one_matches hr,?_⟩
  simpa only [Nat.cast_one,neg_one_mul] using! first_correction.outer a hu.rows

theorem pair_pv (n : ℝ → ℝ) {d M L : ℝ} (hn : Continuous n)
    (hd : 0 < d) (hz : ∀ x ∈ Icc 0 d, n x = 0) (hb : ∀ x, |n x| ≤ M)
    (hL : 0 ≤ L) (hl : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |n x - n y| ≤ L * |x-y|) :
    let K := fun r s : ℝ => 1/r^4 * (1/(s-r) + 1/s - 2/r * log (s/|r-s|))
    let U := fun r a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    D (profile (5/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => n s * K r s) (U r a)) ∧
        Tendsto (fun a => ∫ s in U r a, n s * K r s) (𝓝[>] 0) (𝓝 (g r))) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -2 * (D (profile (5/2) n)).toReal := by
  have a := gap_profile hn hd hz hb
  have hu := gap_lip a hd hz hL hl
  have he : index 2 = 5/2 := by norm_num [index]
  rw [← he] at a hu ⊢
  refine ⟨a.finite,_,second_correction.principal_cont a hu.rows,
    fun _ hr => second_correction.inner a hu.rows pair_matches hr,?_⟩
  simpa only [Nat.cast_ofNat] using! second_correction.outer a hu.rows

end DeGregorio.Ray

module
public import DeGregorio.OneSidedStrain

/-!
# The one-sided identity of Section 4

The source is extended by zero to the negative ray. The Hilbert
transform g of the negative source is specified by its physical
principal value, including at the endpoint x = 0.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DeGregorio.Ray

theorem one_sided_identity (n : ℝ → ℝ) {R L : ℝ} (hn : Continuous n)
    (hR : 0 < R) (h₀ : ∀ x : ℝ, x ≤ 0 → n x = 0) (hz : ∀ x : ℝ, R ≤ x → n x = 0)
    (hL : 0 ≤ L) (hl : ∀ x y : ℝ, |n x - n y| ≤ L * |x-y|) :
    let U := fun x a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-x|}
    let W := fun (g : ℝ → ℝ) (x : ℝ) =>
      n x / x^2 * (g x - (∫ b in (0:ℝ)..x, g b) / x)
    D (profile (3/2) n) ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, Continuous g ∧
      (∀ x : ℝ,
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => -n s / (π*(x-s))) (U x a)) ∧
        Tendsto (fun a => ∫ s in U x a, -n s / (π*(x-s))) (𝓝[>] 0) (𝓝 (g x))) ∧
      IntegrableOn (W g) (Ioi 0) ∧
      2 * π * (∫ x in Ioi (0:ℝ), W g x) = -(D (profile (3/2) n)).toReal := by
  have h : Line.Compact n R L := ⟨⟨hn,hL,hl⟩,hR,h₀,hz⟩
  obtain ⟨hD,g,_,hg,hi,he⟩ := one_pv n hn hR hz (h₀ 0 le_rfl) hL (fun x y _ _ => hl x y)
  obtain ⟨hj,hq⟩ := h.one_integral (g := g) hg hi
  exact ⟨hD,Line.strain n,h.cont_transform.const_mul _,h.strain_pv,hj,hq.trans he⟩

end DeGregorio.Ray

module
public import DeGregorio.CaptureRow

/-! # Integrating a finite cover and retaining each full centered form -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {ι : Type*} {X : ι → ℝ} {Z A : Finset ι} {f : ℝ → ℝ} {a b z r W : ℝ}

theorem cover_integral {F D H : ℝ → ℝ} {G : ι → ℝ → ℝ}
    (hf : IntegrableOn F (Ioi 0)) (hd : IntegrableOn D (Ioc 0 π))
    (hh : IntegrableOn H (Ioi π)) (hg : ∀ i ∈ Z, IntegrableOn (G i) (Ioi 0))
    (hn : ∀ i ∈ Z, ∀ r, 0 < r → 0 ≤ G i r)
    (hc : ∀ r ∈ Ioc (0:ℝ) π, F r ≤ D r + ∑ i ∈ Z, G i r)
    (ht : ∀ r, π ≤ r → F r ≤ H r) :
    (∫ r in Ioi (0:ℝ), F r) ≤ (∫ r in Ioc 0 π, D r) + (∫ r in Ioi π, H r) +
      ∑ i ∈ Z, ∫ r in Ioi (0:ℝ), G i r := by
  have hl := hf.mono_set (Ioc_subset_Ioi_self : Ioc 0 π ⊆ Ioi (0:ℝ))
  have hr := hf.mono_set (Ioi_subset_Ioi pi_pos.le)
  have hi (i) (h : i ∈ Z) := (hg i h).mono_set (Ioc_subset_Ioi_self : Ioc 0 π ⊆ Ioi (0:ℝ))
  have hs := integrable_finsetSum Z hi
  have hv := setIntegral_mono_on hl (hd.add hs) measurableSet_Ioc hc
  rw [integral_add' hd hs,integral_finsetSum Z hi] at hv
  have hu := setIntegral_mono_on hr hh measurableSet_Ioi (fun r h => ht r (mem_Ioi.mp h).le)
  have hp : (∑ i ∈ Z, ∫ r in Ioc 0 π, G i r) ≤ ∑ i ∈ Z, ∫ r in Ioi 0, G i r := by
    apply Finset.sum_le_sum
    intro i hz
    refine setIntegral_mono_set (hg i hz) ?_ (Eventually.of_forall fun _ h => h.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r h
    exact hn i hz r h
  nth_rw 1 [← Ioc_union_Ioi_eq_Ioi pi_pos.le]
  rw [setIntegral_union (by
    exact disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h') measurableSet_Ioi hl hr]
  exact (add_le_add (hv.trans (add_le_add le_rfl hp)) hu).trans_eq (add_right_comm ..)

theorem against_integral (hf : SmoothDatum f) (hz : f z = 0) :
    Integrable (through against f z) Ray.ray ∧
      (∫ r, through against f z r ∂Ray.ray) = central f z + aligned f z := by
  have hi := (through_integral (opp_int hf hz)).1
  have hj := (through_integral (same_int hf hz)).1
  have he : through against f z = fun r => through opp f z r + through same f z r :=
    funext (through_add hf.1.continuous z)
  rw [he,integral_add hi hj]
  exact ⟨hi.add hj,rfl⟩

end DeGregorio.Crossing

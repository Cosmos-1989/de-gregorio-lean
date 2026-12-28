module
public import DeGregorio.MixedRows

/-! # Translating a column of the physical mixed kernel -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Mixed


def column (v p : ℝ → ℝ) (h : ℝ) (q : ℝ × ℝ) :=
  v q.1 * p (q.2-h) * K q.1 q.2

theorem shift_column {v p : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hv : ∀ x, x ≤ 0 → v x = 0) (hp : ∀ x, x ≤ 0 → p x = 0)
    (av : Admissible (3/2) v) (ap : Admissible (3/2) p) :
    Integrable (column v p h) quadrant ∧
      (∫ q, column v p h q ∂quadrant) = Mixed.physical v p (offset h) := by
  let F := tensor v p (offset h)
  let D := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have hm : quadrant = Ray.plane.restrict D := Measure.prod_restrict _ _
  have hi : Integrable F quadrant := (offset_kernel hh).integral av ap
  rw [hm] at hi
  have hz (q : ℝ × ℝ) (hq : q ∉ D) : F q = 0 := by
    rcases le_or_gt q.1 0 with hu|hu
    · simp [F,tensor,hv _ hu]
    have hw : q.2 ≤ 0 := le_of_not_gt fun ht => hq ⟨hu,ht⟩
    simp [F,tensor,hp _ hw]
  have ht : Integrable F Ray.plane :=
    (integrableOn_iff_integrable_of_support_subset
      (fun q hq => Classical.byContradiction fun hn => hq (hz q hn))).mp hi
  have he : column v p h = fun q => F (q-(0,h)) := by
    ext q
    simp [F,column,tensor,offset]
  have hs (q : ℝ × ℝ) (hq : q ∉ D) : F (q-(0,h)) = 0 := by
    apply hz
    rintro ⟨hx,hy⟩
    simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,mem_Ioi] at hx hy
    exact hq ⟨hx,hh.trans_lt (sub_pos.mp hy)⟩
  rw [he,Mixed.physical,hm]
  refine ⟨((measurePreserving_sub_right Ray.plane (0,h)).integrable_comp_emb
    (MeasurableEquiv.subRight (0,h)).measurableEmbedding |>.mpr ht).integrableOn,?_⟩
  change (∫ q in D, F (q-(0,h)) ∂Ray.plane) = ∫ q in D, F q ∂Ray.plane
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs,integral_sub_right_eq_self,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

end DeGregorio.Local

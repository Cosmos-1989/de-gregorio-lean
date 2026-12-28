module
public import DeGregorio.MeanGap

/-! # Absolute estimates across a moving split and at an open endpoint -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher


structure Absolute (f : ℝ → ℝ) (s : Set ℝ) (K : ℝ) : Prop where
  int : IntegrableOn f s
  estimate : (∫ r in s, |f r|) ≤ K

namespace Absolute
variable {f g : ℝ → ℝ} {s t : Set ℝ} {a b c A B : ℝ}

theorem of_bound (hf : Measurable f) (hs : MeasurableSet s) (hg : IntegrableOn g s)
    (he : ∀ r ∈ s, |f r| ≤ g r) : Absolute f s (∫ r in s, g r) := by
  have ha : ∀ᵐ r ∂volume.restrict s, |f r| ≤ g r :=
    (ae_restrict_mem hs).mono he
  have hi := hg.integrable.mono' hf.aestronglyMeasurable
    (ha.mono (fun r h => (norm_eq_abs _).trans_le h))
  exact ⟨hi,integral_mono_ae hi.abs hg ha⟩

theorem of_zero (hs : MeasurableSet s) (he : ∀ r ∈ s, f r = 0) : Absolute f s 0 := by
  have hv : f =ᵐ[volume.restrict s] (fun _ => 0) := (ae_restrict_mem hs).mono he
  refine ⟨(integrable_zero _ _ _).congr hv.symm,?_⟩
  rw [integral_eq_zero_of_ae (hv.mono (fun r hr => by simp [hr]))]

theorem enlarge (h : Absolute f s A) (he : A ≤ B) : Absolute f s B :=
  ⟨h.int,h.estimate.trans he⟩

theorem lower (h : Absolute f s A) : -A ≤ ∫ r in s, f r :=
  (abs_le.mp (abs_integral_le_integral_abs.trans h.estimate)).1

theorem union (h : Absolute f s A) (k : Absolute f t B) (hd : Disjoint s t) (ht : MeasurableSet t) :
    Absolute f (s ∪ t) (A+B) := by
  refine ⟨integrableOn_union.mpr ⟨h.int,k.int⟩,?_⟩
  rw [setIntegral_union hd ht h.int.integrable.abs k.int.integrable.abs]
  exact add_le_add h.estimate k.estimate

theorem join (h : Absolute f (Ioc a b) A) (k : Absolute f (Ioc b c) B) (hab : a ≤ b) (hbc : b ≤ c) :
    Absolute f (Ioc a c) (A+B) := by
  rw [← Set.Ioc_union_Ioc_eq_Ioc hab hbc]
  exact h.union k (disjoint_left.mpr fun _ x y => y.1.not_ge x.2) measurableSet_Ioc

theorem extend (h : Absolute f (Ioc a b) A) (hab : a ≤ b) (hz : ∀ x, b ≤ x → f x = 0) :
    Absolute f (Ioi a) A := by
  have ht : Absolute f (Ioi b) 0 :=
    of_zero measurableSet_Ioi (fun x hx => hz x (mem_Ioi.mp hx).le)
  simpa only [Ioc_union_Ioi_eq_Ioi hab,add_zero] using
    h.union ht Ioc_disjoint_Ioi_same measurableSet_Ioi

end Absolute
end DeGregorio.Local

module
public import DeGregorio.CenterForms
public import DeGregorio.SoftIntegral

/-! # An upper bound by windows across a finite set of centers -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


variable {ι : Type*} {X : ι → ℝ} {Z : Finset ι} {a b r : ℝ}

theorem window_int {g : ℝ → ℝ} (hg : Continuous g) (hab : a ≤ b) :
    Integrable ((Ioo a b).indicator g) ∧
    (∫ x, (Ioo a b).indicator g x) = (∫ x in a..b, g x) := by
  rw [integrable_indicator_iff measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  exact ⟨(hg.integrableOn_Icc).mono_set Ioo_subset_Icc_self,rfl⟩

theorem window_cover {F G : ℝ → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hn : ∀ x, 0 ≤ G x) (ha : a ≤ b) (hr : 0 < r)
    (hc : ∀ x ∈ Ioo a b, 0 < F x →
      F x ≤ G x ∧ ∃ i ∈ Z, X i ∈ Ioo x (x+r)) :
    (∫ x in a..b, F x) ≤ ∑ i ∈ Z, ∫ x in X i-r..X i, G x := by
  let H := fun i => (Ioo (X i-r) (X i)).indicator G
  have hi (i) := window_int hg (sub_le_self (X i) hr.le)
  have hj (i) (_ : i ∈ Z) : Integrable (H i) := (hi i).1
  have hp (i) (x) : 0 ≤ H i x := indicator_nonneg (fun y _ => hn y) _
  have hv (x) : (Ioo a b).indicator F x ≤ ∑ i ∈ Z, H i x := by
    have h₀ : 0 ≤ ∑ i ∈ Z, H i x := Finset.sum_nonneg (fun i _ => hp i x)
    by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx]
      rcases le_or_gt (F x) 0 with hh|hh
      · exact hh.trans h₀
      obtain ⟨hb,i,hi',hl,hu⟩ := hc x hx hh
      refine le_trans ?_ (Finset.single_le_sum (f:=fun j => H j x)
        (fun j _ => hp j x) hi')
      rwa [show H i x = G x from indicator_of_mem (show x ∈ Ioo (X i-r) (X i) from
        ⟨by linarith,hl⟩) G]
    rwa [indicator_of_notMem hx]
  have he := integral_mono (window_int hf ha).1 (integrable_finsetSum Z hj) hv
  rw [(window_int hf ha).2,integral_finsetSum Z hj] at he
  exact he.trans_eq (Finset.sum_congr rfl fun i _ => (hi i).2)

def Captures (f : ℝ → ℝ) (X : ι → ℝ) (Z : Finset ι) (a W : ℝ) :=
  ∀ x ∈ Ioo a (a+2*π), ∀ y ∈ Ioc x (x+π), f x < -W → W < f y →
    ∃ i ∈ Z, X i ∈ Ioo x y

def Separates (f : ℝ → ℝ) (X : ι → ℝ) (A : Finset ι) (z W : ℝ) :=
  ∀ x y, z ∈ Ioo x y → y-x ≤ π → 0 < f x * f y → W < |f x| → W < |f y| →
    ∃ i ∈ A, X i ∈ Ioo x y

end DeGregorio.Crossing

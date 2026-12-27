module
public import DeGregorio.FlatData
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! # Nonflat zeros are isolated by repeated applications of Rolle's theorem -/

@[expose] public section
open Set Filter Topology
namespace DeGregorio

def IsolatedZero (f : ℝ → ℝ) (z : ℝ) : Prop :=
  f z = 0 ∧ ∀ᶠ y in 𝓝 z, f y = 0 → y = z

theorem isolated_of_jet {f : ℝ → ℝ} (hf : SmoothDatum f) {x : ℝ} (n : ℕ)
    (hn : iteratedDeriv n f x ≠ 0) : ∀ᶠ y in 𝓝 x, f y = 0 → y = x := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero] at hn
    exact (hf.1.continuous.continuousAt.eventually_ne hn).mono fun _ he h => (he h).elim
  | succ n ih =>
    by_cases hx : f x = 0
    · rw [iteratedDeriv_succ'] at hn
      obtain ⟨a,b,hx',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        (show {y | deriv f y = 0 → y = x} ∈ 𝓝 x from ih hf.derivative hn)
      filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
      intro he
      rcases lt_trichotomy x y with h|h|h
      · obtain ⟨z,hz,hd⟩ := exists_deriv_eq_zero h hf.1.continuous.continuousOn (hx.trans he.symm)
        exact (hz.1.ne (hab ⟨hx'.1.trans hz.1,hz.2.trans hy.2⟩ hd).symm).elim
      · exact h.symm
      · obtain ⟨z,hz,hd⟩ := exists_deriv_eq_zero h hf.1.continuous.continuousOn (he.trans hx.symm)
        exact (hz.2.ne (hab ⟨hy.1.trans hz.1,hz.2.trans hx'.2⟩ hd)).elim
    · exact (hf.1.continuous.continuousAt.eventually_ne hx).mono fun _ he h => (he h).elim

theorem accumulation_flat {f : ℝ → ℝ} (hf : SmoothDatum f) {x : ℝ} (hx : f x = 0)
    (ha : ¬IsolatedZero f x) : Flat.Vanishes f x :=
  fun n => Classical.byContradiction (fun hn => ha ⟨hx, isolated_of_jet hf n hn⟩)

theorem finite_isolated {f : ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s)
    (hf : ∀ x ∈ s, IsolatedZero f x) : s.Finite := by
  refine hs.induction_on (p := Set.Finite) finite_empty
    (fun _ _ h ht => ht.subset h) (fun _ _ hu hv => hu.union hv) ?_
  intro x hx
  refine ⟨{x}, ?_, finite_singleton x⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hf x hx).2] with y hy he
  exact he (hf y hy).1

end DeGregorio

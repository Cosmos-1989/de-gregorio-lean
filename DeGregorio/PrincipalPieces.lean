module
public import DeGregorio.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Passing from signed primitives to absolute masses

The sign intervals need only cover the points where the omitted
bound fails. In particular their complement may have infinitely
many components. No disjointness assumption is used here.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Pieces

def uniform (f : ℝ → ℝ) (a b : ℝ) :=
  (∀ s ∈ Ioo a b, 0 ≤ f s) ∨ (∀ s ∈ Ioo a b, f s ≤ 0)

theorem abs_primitive {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (h : uniform f a b) :
    (∫ t in Ioo a b, |f t|) = |∫ t in a..b, f t| := by
  rw [intervalIntegral.integral_of_le ab,integral_Ioc_eq_integral_Ioo]
  rcases h with hp|hn
  · rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo hp)]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => abs_of_nonneg (hp t ht)
  rw [abs_of_nonpos (setIntegral_nonpos measurableSet_Ioo hn),← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => abs_of_nonpos (hn t ht)

theorem absolute_mass {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {y M E : ℝ}
    (hf : Continuous f) (hy : 0 ≤ y) (he : 0 ≤ E)
    (hp : ∀ s ∈ Icc 0 y, |∫ r in (0:ℝ)..s, f r| ≤ M)
    (a b : ι → ℝ) (h : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ y ∧
      ((∀ t ∈ Ioo (a i) (b i), 0 ≤ f t) ∨ (∀ t ∈ Ioo (a i) (b i), f t ≤ 0)))
    (cover : ∀ t ∈ Ioo 0 y, |f t| ≤ E ∨ ∃ i, t ∈ Ioo (a i) (b i)) :
    (∫ t in (0:ℝ)..y, |f t|) ≤ y*E + (Fintype.card ι:ℝ)*(2*M) := by
  let A := fun i => (Ioo (a i) (b i)).indicator (fun t => |f t|)
  have hi : IntegrableOn (fun t => |f t|) (Ioo 0 y) :=
    hf.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hj (i : ι) : IntegrableOn (A i) (Ioo 0 y) := hi.indicator measurableSet_Ioo
  have hb (i : ι) : (∫ t in Ioo 0 y, A i t) ≤ 2*M := by
    obtain ⟨ha,hab,hb,hs⟩ := h i
    dsimp only [A]
    rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr
      (Ioo_subset_Ioo ha hb),abs_primitive hab hs]
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 (a i)) (hf.intervalIntegrable (a i) (b i))
    rw [eq_sub_of_add_eq' hs]
    refine (abs_sub _ _).trans ?_
    linarith only [hp (b i) ⟨ha.trans hab,hb⟩,hp (a i) ⟨ha,hab.trans hb⟩]
  have hk : IntegrableOn (fun _ : ℝ => E) (Ioo 0 y) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm := integrable_finsetSum Finset.univ (fun i _ => hj i)
  rw [intervalIntegral.integral_of_le hy,integral_Ioc_eq_integral_Ioo]
  refine le_trans (setIntegral_mono_on hi (hk.add hm) measurableSet_Ioo ?_) ?_
  · intro t ht
    have hn (i : ι) : 0 ≤ A i t :=
      indicator_nonneg (fun _ _ => abs_nonneg _) _
    rw [Pi.add_apply]
    rcases cover t ht with h0|⟨i,hi⟩
    · exact h0.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j))
    refine le_add_of_nonneg_left he |>.trans' ?_
    exact (indicator_of_mem hi _).symm.le.trans
      (Finset.single_le_sum (f := fun j => A j t) (fun j _ => hn j) (Finset.mem_univ i))
  rw [integral_add' hk hm,integral_finsetSum Finset.univ (fun i _ => hj i),
    setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left hy,smul_eq_mul]
  refine add_le_add le_rfl ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

end DeGregorio.Pieces

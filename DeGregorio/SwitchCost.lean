module
public import DeGregorio.PiecewiseGrowth

/-! # Integrable production along a monotone schedule -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


variable {T C : ℝ} {i : ℝ → ℕ} {F P D : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

theorem switch_cost (ht : 0 ≤ T) (hT : T ≤ 1)
    (hi : MonotoneOn i (Icc 0 T)) (h₀ : i 0 = 0)
    (hC : 0 ≤ C) (hc : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hj : ∀ n t, t ∈ Icc 0 T → i t ≤ n → F (n+1) t ≤ F n t)
    (he : 0 ≤ F (i T) T) (hg : ContinuousOn G (Icc 0 T))
    (hg' : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (hp : ∀ n, ContinuousOn (P n) (Icc 0 T))
    (hD : ∀ n, Measurable (D n)) (hn : ∀ n t, 0 ≤ D n t)
    (hd : ∀ n t, t ∈ Ioo 0 T → HasDerivAt (F n) (P n t) t)
    (hs : ∀ t ∈ Icc 0 T, P (i t) t + D (i t) t/2 ≤ C*F (i t) t + G t) :
    IntervalIntegrable (fun t => D (i t) t) volume 0 T ∧
    (∫ t in (0:ℝ)..T, D (i t) t) ≤ 2*exp C * (F 0 0 + ∫ t in (0:ℝ)..T, G t) := by
  have hk (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc 0 T, i t = n → D n t/2 ≤ M := by
    have hv := (((hc n).const_mul C).add hg).sub (hp n)
    obtain ⟨B,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    refine ⟨max 0 B,le_max_left ..,fun t h ht' => ?_⟩
    have hu := hs t h
    rw [ht'] at hu
    have h₁ : C*F n t+G t-P n t ≤ B := (le_abs_self _).trans (hb t h)
    exact le_trans (by linarith only [hu,h₁] : D n t/2 ≤ B) (le_max_right ..)
  choose M hm hb using hk
  let A (n : ℕ) (t : ℝ) := min (D n t/2) (M n)
  have ha (n : ℕ) (t : ℝ) : 0 ≤ A n t := le_min (div_nonneg (hn n t) two_pos.le) (hm n)
  have hA (n : ℕ) : IntervalIntegrable (A n) volume 0 T := by
    have hm' : Measurable (A n) := ((hD n).div_const _).min measurable_const
    exact (intervalIntegrable_const (c:=M n)).mono_fun' hm'.aestronglyMeasurable
      (Eventually.of_forall (fun s => by dsimp only; rw [norm_eq_abs,abs_of_nonneg (ha n s)]; exact min_le_right ..))
  have heq (t : ℝ) (h : t ∈ Icc 0 T) : A (i t) t = D (i t) t/2 := min_eq_left (hb _ _ h rfl)
  have hu := controlled_switches ht hT hi h₀ hC hc hj he (hg.intervalIntegrable_of_Icc ht)
    hg' hA (fun t _ => ha _ t) (fun t ht' => ⟨_,hd _ t ht',by
      rw [heq _ (Ioo_subset_Icc_self ht')]
      exact hs t (Ioo_subset_Icc_self ht')⟩)
  have hB : EqOn (fun t => D (i t) t) (fun t => A (i t) t * 2) (Icc 0 T) := by
    intro t hh
    dsimp only
    rw [heq t hh,div_mul_cancel₀ _ (by norm_num)]
  have hi' := (scheduled_integral ht hi hA).mul_const 2
  constructor
  · rwa [intervalIntegrable_iff_integrableOn_Icc_of_le ht,
      integrableOn_congr_fun hB measurableSet_Icc,← intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  rw [intervalIntegral.integral_congr (by rwa [uIcc_of_le ht] :
    EqOn (fun t => D (i t) t) (fun t => A (i t) t * 2) (uIcc 0 T)),
    intervalIntegral.integral_mul_const]
  linarith only [hu]

end DeGregorio.Material

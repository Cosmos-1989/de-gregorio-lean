module
public import DeGregorio.Fields

/-!
# The compact-time bounds in Theorem 1.1

For smooth space-time fields the integer Sobolev norm is bounded on
each compact strip. The strain maximum is continuous in time and the
comparison with finitely many continuous trajectories has constant N.
-/

@[expose] public section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio

theorem continuous_supNorm {f : Field} (h : Smooth f) :
    Continuous (fun t => supNorm (f t)) :=
  isCompact_Icc.continuous_sSup (f := fun t x => |f t x|) (ContDiff.continuous h).abs

theorem supNorm_bound {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * π)) (x : ℝ) : |f x| ≤ supNorm f := by
  obtain ⟨y,hy,he⟩ := hp.exists_mem_Ico two_pi_pos x 0
  rw [zero_add] at hy
  rw [he]
  exact le_csSup (isCompact_Icc.image hf.abs).bddAbove
    (mem_image_of_mem _ (Ico_subset_Icc_self hy))

theorem sobolev_strip {w : Field} (hw : Smooth w) (T : ℝ) :
    ∃ M, ∀ t ∈ Icc (-T) T, sobolev3 (w t) ≤ M := by
  have hc (j : ℕ) := (isCompact_Icc (a := -T) (b := T) |>.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))).exists_bound_of_continuousOn
      (ContDiff.continuous (hw.jet j)).continuousOn
  choose C hC using hc
  refine ⟨√(∑ j ∈ Finset.range 4, (2 * π) * C j ^ 2), fun t ht => ?_⟩
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have he : Continuous (iteratedDeriv j (w t)) := ((hw.jet j).space t).continuous
  have hint := intervalIntegral.integral_mono_on two_pi_pos.le
    ((he.pow 2).intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := C j ^ 2)) (fun x hx => by
      have hs : |iteratedDeriv j (w t) x| ≤ C j := by
        simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using hC j (t,x) ⟨ht,hx⟩
      simpa only [Pi.pow_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hs 2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Pi.pow_apply] using hint

theorem strip_bound {w u : Field} (hw : Smooth w) (hu : Smooth u) (T : ℝ) :
    StripBound w u T := by
  obtain ⟨C,hC⟩ := sobolev_strip hw T
  exact ⟨(continuous_supNorm hu.space_smooth).intervalIntegrable _ _,
    C + ∫ t in -T..T, supNorm (dx u t), fun s hs => add_le_add_left (hC s hs) _⟩

/-- The estimate after Theorem 1.1 holds even without a zero constraint
on the trajectories. Repeated trajectories are allowed. -/
theorem trajectory_sum {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    {u : Field} (hs : Smooth u) (hp : Periodic u)
    (X : ι → ℝ → ℝ) (hx : ∀ i, Continuous (X i)) :
    (∫ t in a..b, ∑ i, |dx u t (X i t)|) ≤
      Fintype.card ι * ∫ t in a..b, supNorm (dx u t) := by
  have hf := hs.space_smooth
  have hc : Continuous (fun t => ∑ i, |dx u t (X i t)|) :=
    continuous_finsetSum _ (fun i _ => ((ContDiff.continuous hf).comp
      (continuous_id.prodMk (hx i))).abs)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
    ((continuous_supNorm hf).intervalIntegrable _ _ |>.const_mul _) (fun t _ => ?_)
  have he (i : ι) := supNorm_bound (hf.space t).continuous (hp.space t) (X i t)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

/-- The compact strip conclusion and the bound on finitely many trajectories,
conditional only on smoothness and periodicity of the velocity in space. -/
theorem compact_bounds {ι : Type*} [Fintype ι] {T : ℝ} (hT : 0 ≤ T)
    (w u : ℝ → ℝ → ℝ) (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hp : ∀ t, Function.Periodic (u t) (2 * π))
    (X : ι → ℝ → ℝ) (hx : ∀ i, Continuous (X i)) :
    let M := fun t => sSup ((fun x => |deriv (u t) x|) '' Icc 0 (2 * π))
    let H := fun t => √(∑ j ∈ Finset.range 4, ∫ x in (0 : ℝ)..(2 * π), iteratedDeriv j (w t) x ^ 2)
    IntervalIntegrable M volume (-T) T ∧
    (∃ C : ℝ, ∀ t ∈ Icc (-T) T, H t + (∫ s in -T..T, M s) ≤ C) ∧
    (∫ t in -T..T, ∑ i, |deriv (u t) (X i t)|) ≤ Fintype.card ι * ∫ t in -T..T, M t := by
  have hb := strip_bound (w := w) (u := u) hw hu T
  exact ⟨hb.1, hb.2, trajectory_sum (u := u) (neg_le_self hT) hu hp X hx⟩

end DeGregorio

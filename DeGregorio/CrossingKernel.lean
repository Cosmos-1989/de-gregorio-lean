module
public import DeGregorio.Interval

/-!
# The polynomial contributed by one linear crossing

Use two translates of the compact kernel. This keeps a full contribution
even for a crossing at the seam of the chosen period.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace DeGregorio.Flux

def bump (a r x : ℝ) := max ((a-x)*(x+r-a)) 0
def wrapped (a r x : ℝ) := bump a r x + bump (a+2*π) r x
def Hit (a r x : ℝ) := a ∈ Ioo x (x+r) ∨ a+2*π ∈ Ioo x (x+r)

theorem bump_nonneg (a r x : ℝ) : 0 ≤ bump a r x := le_max_right _ _
theorem wrapped_nonneg (a r x : ℝ) : 0 ≤ wrapped a r x := add_nonneg (bump_nonneg ..) (bump_nonneg ..)
theorem bump_continuous (a r : ℝ) : Continuous (bump a r) := by unfold bump; fun_prop
theorem wrapped_continuous (a r : ℝ) : Continuous (wrapped a r) :=
  (bump_continuous _ _).add (bump_continuous _ _)

theorem bump_eq {a r x : ℝ} (h : a ∈ Icc x (x+r)) : bump a r x = (a-x)*(x+r-a) :=
  max_eq_left (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2))

theorem bump_zero {a r x : ℝ} (hr : 0 ≤ r) (h : a ∉ Ioo x (x+r)) : bump a r x = 0 := by
  refine max_eq_right ?_
  rw [mem_Ioo, not_and_or] at h
  rcases h with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem wrapped_zero {a r x : ℝ} (hr : 0 ≤ r) (h : ¬Hit a r x) : wrapped a r x = 0 := by
  rw [wrapped, bump_zero hr (not_or.mp h).1, bump_zero hr (not_or.mp h).2, add_zero]

theorem bump_integral {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (∫ x in a-r..a, bump a r x) = r^3/6 := by
  let F := fun x => (a-x)^3/3 - r*(a-x)^2/2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := bump a r) (a := a-r) (b := a) (fun x hx => by
      rw [uIcc_of_le (sub_le_self a hr)] at hx
      have hd := (hasDerivAt_id' x).const_sub a
      rw [bump_eq (show a ∈ Icc x (x+r) from ⟨hx.2,by linarith [hx.1]⟩)]
      refine (((hd.fun_pow 3).div_const 3).fun_sub
        (((hd.fun_pow 2).const_mul r).div_const 2)).congr_deriv ?_
      ring)
    ((bump_continuous _ _).intervalIntegrable _ _)
  rw [he]
  unfold F
  ring

theorem wrapped_integral {r a : ℝ} (hr : 0 ≤ r) (hp : r ≤ 2*π) (ha : a ∈ Ico 0 (2*π)) :
    (∫ x in (0 : ℝ)..(2*π), wrapped a r x) = r^3/6 := by
  have hc := bump_continuous a r
  have he : bump (a + 2*π) r = fun x => bump a r (x-2*π) := by
    funext x
    unfold bump
    congr 1
    ring
  have hl : (∫ x in -(2*π)..(a-r), bump a r x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := -(2*π)) (b := a-r)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [ha.1] : -(2*π) ≤ a-r)]
    exact fun _ hx => bump_zero hr (fun h => by linarith [hx.2,h.2])
  have hu : (∫ x in a..(2*π), bump a r x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := 2*π)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.2.le]
    exact fun _ hx => bump_zero hr (fun h => h.1.not_ge hx.1)
  unfold wrapped
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((bump_continuous _ _).intervalIntegrable _ _), he,
    intervalIntegral.integral_comp_sub_right, zero_sub, sub_self, add_comm,
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(2*π)) (a-r)) (hc.intervalIntegrable _ a)
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-(2*π)) a) (hc.intervalIntegrable _ (2*π))
  rw [← h₂, hu, ← h₁, hl, zero_add, add_zero, bump_integral hr]

end DeGregorio.Flux

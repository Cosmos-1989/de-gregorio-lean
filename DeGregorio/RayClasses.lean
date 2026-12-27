module
public import DeGregorio.RayProfile
public import DeGregorio.Strip

/-!
# The two classes of densities on rays

A gap at the origin suffices for the ordered-pair profiles. For the
one-sided moment, linear growth at zero and a compact upper support
bound replace the gap. No smoothness of the density beyond continuity
is required.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped ENNReal
namespace DeGregorio.Ray

theorem gap_profile {n : ℝ → ℝ} {d M : ℝ} (hn : Continuous n)
    (hd : 0 < d) (hz : ∀ x ∈ Icc 0 d, n x = 0) (hb : ∀ x, |n x| ≤ M) :
    Admissible (5/2) n := by
  have hm := (abs_nonneg _).trans (hb 0)
  apply admissible_of_bounds (a := log d) (M := M) hn (by norm_num : (-3/2:ℝ) < 0)
  · intro t ht
    have he := (le_log_iff_exp_le hd).mp ht
    have hi := profile_bound (α := 5/2) (n := n) (t := t) (M := 0)
      (fun x hx => by rw [hz x ⟨hx.1,hx.2.trans he⟩, abs_zero])
    simp only [zero_mul] at hi
    exact ⟨hi.1.trans (by positivity),hi.2.trans (by positivity)⟩
  intro t _
  simpa only [show (1:ℝ) - 5/2 = -3/2 by norm_num] using
    profile_bound (α := 5/2) (n := n) (t := t) (fun x _ => hb x)

theorem compact_profile {n : ℝ → ℝ} {R M : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (hb : ∀ x, 0 ≤ x → |n x| ≤ M*x) :
    Admissible (3/2) n := by
  let C := max M |∫ x in (0 : ℝ)..R, n x|
  have hc : M ≤ C := le_max_left _ _
  have hm : 0 ≤ C := (abs_nonneg _).trans (le_max_right _ _)
  apply admissible_of_bounds (a := log R) (M := C) hn (by norm_num : (-3/2:ℝ) < 0)
  · intro t _
    have he (x : ℝ) (hx : x ∈ Icc 0 (exp t)) : |n x| ≤ C * exp t :=
      (hb x hx.1).trans (mul_le_mul hc hx.2 hx.1 hm)
    have hi := profile_bound (α := 3/2) he
    have ha : C * exp t * exp ((1-3/2)*t) = C * exp ((1/2)*t) := by
      rw [mul_assoc, ← exp_add, show t+(1-3/2)*t = (1/2)*t by ring]
    rwa [ha] at hi
  intro t ht
  have hr := (log_lt_iff_lt_exp hR).mp ht
  have he : (∫ x in R..exp t, n x) = 0 := by
    rw [← intervalIntegral.integral_zero (a := R) (b := exp t)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hr.le]
    exact fun x hx => hz x hx.1
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hn.intervalIntegrable (μ := volume) 0 R) (hn.intervalIntegrable R (exp t))
  rw [he,add_zero] at hi
  constructor
  · rw [profile_exp]
    dsimp only
    rw [← hi, abs_mul, abs_of_pos (exp_pos _), mul_comm, neg_div]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  rw [transformed,hz _ hr.le,mul_zero,abs_zero]
  positivity

theorem gap_of_strict {v : ℝ → ℝ} (hv : Continuous v) (h : v 0 < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Icc 0 d, max (v x) 0 = 0 := by
  have he := hv.continuousAt.eventually (gt_mem_nhds h)
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ/2,half_pos hδ,fun x hx => max_eq_right (le_of_lt (hb ?_))⟩
  rw [Real.dist_eq, sub_zero,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self hδ)

theorem both_profiles (v : ℝ → ℝ) (hv : Continuous v) (hp : Function.Periodic v (2*π)) :
    (∀ y, v y < 0 → D (incoming v y) ≠ ⊤) ∧
    (∀ x, 0 < v x → D (outgoing v x) ≠ ⊤) := by
  have hm := supNorm_bound hv hp
  have hs (z : ℝ) : 0 ≤ supNorm v := (abs_nonneg _).trans (hm z)
  constructor
  · intro y hy
    have hc : Continuous (fun b => v (y-b)) := by fun_prop
    obtain ⟨d,hd,hz⟩ := gap_of_strict hc (by simpa)
    have hb (b : ℝ) : |max (v (y-b)) 0| ≤ supNorm v := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hm (y-b))) (hs 0)
    exact (gap_profile (hc.max continuous_const) hd hz hb).finite
  intro x hx
  have hc : Continuous (fun b => -v (x+b)) := by fun_prop
  obtain ⟨d,hd,hz⟩ := gap_of_strict hc (by simpa)
  have hb (b : ℝ) : |max (-v (x+b)) 0| ≤ supNorm v := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (hm (x+b))) (hs 0)
  exact (gap_profile (hc.max continuous_const) hd hz hb).finite

theorem one_sided_profile (n : ℝ → ℝ) {R M : ℝ} (hn : Continuous n)
    (hR : 0 < R) (hz : ∀ x, R ≤ x → n x = 0) (hb : ∀ x, 0 ≤ x → |n x| ≤ M*x) :
    let F := profile (3/2) n
    Integrable (fun t => F t^2) ∧ Integrable (fun t => deriv F t ^ 2) ∧ D F ≠ ⊤ := by
  have h := compact_profile hn hR hz hb
  have he : deriv (profile (3/2) n) = gradient (3/2) n :=
    funext fun t => (profile_deriv _ hn t).deriv
  intro F
  unfold F
  rw [he]
  exact ⟨h.primitive.square,h.derivative.square,h.finite⟩

end DeGregorio.Ray

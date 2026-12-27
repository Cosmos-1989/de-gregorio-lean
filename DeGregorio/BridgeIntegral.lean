module
public import DeGregorio.BridgeUpper
public import DeGregorio.WindowPrimitive

/-! # The bracket comparison with both cutoffs still present -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Line
open Flux

theorem bridge_integral {f : ℝ → ℝ} {l b r a : ℝ} (hf : Continuous f)
    (hb : l ≤ b) (hr : 0 < r) (ha : 0 < a) (y : ℝ) :
    let W := fun z => f z * bridge r a (y-z) / r^4
    IntervalIntegrable W volume l b ∧
      bracket (window f l b a) (y-r) r / r^4 = ∫ z in l..b, W z := by
  let A := fun x z => f z * pole a (x-z)
  let B := fun x z => f z * capped a (x-z)
  have hi (x : ℝ) : IntervalIntegrable (A x) volume l b := window_int hf ha x
  have hj (x : ℝ) : IntervalIntegrable (B x) volume l b :=
    (hf.mul ((capped_cont ha).comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have he : (fun z => f z * bridge r a (y-z) / r^4) =
      fun z => (A (y-r) z + A y z - 2/r*(B y z-B (y-r) z))/r^4 := by
    funext z
    unfold bridge A B
    rw [sub_right_comm y z r]
    ring
  dsimp only
  rw [he]
  refine ⟨(((hi _).add (hi _)).sub (((hj _).sub (hj _)).const_mul _)).div_const _,?_⟩
  rw [bracket,sub_add_cancel,window_primitive hf hb ha (sub_le_self y hr.le),
    intervalIntegral.integral_div,intervalIntegral.integral_sub ((hi _).add (hi _))
      (((hj _).sub (hj _)).const_mul _),intervalIntegral.integral_add (hi _) (hi _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hj _) (hj _)]
  rfl

theorem finite_comparison {f : ℝ → ℝ} {y b d r a : ℝ} (hf : Continuous f)
    (hp : ∀ s, 0 ≤ f s) (hg : ∀ s, |s| ≤ d → f (y-s) = 0)
    (hb : 0 ≤ b) (ha : 0 < a) (hd : a ≤ d) (hr : 4*a ≤ r)
    (hi : Integrable (piece (fun s => f (y-s)) r a)) :
    bracket (window f (y-b) (y+b) a) (y-r) r / r^4 ≤
      ∫ s in -b..b, piece (fun s => f (y-s)) r a s := by
  have hs : y-b ≤ y+b := by linarith
  obtain ⟨hj,he⟩ := bridge_integral hf hs (by linarith : 0 < r) ha y
  let G := piece (fun s => f (y-s)) r a
  have hk : IntervalIntegrable (fun z => G (y-z)) volume (y-b) (y+b) := by
    have hv := (hi.intervalIntegrable (a := b) (b := -b)).comp_sub_left y
    rw [sub_neg_eq_add] at hv
    exact hv
  have hv := intervalIntegral.integral_comp_sub_left (a := y-b) (b := y+b) G y
  rw [sub_sub_cancel,show y-(y+b) = -b by ring] at hv
  rw [he,← hv]
  exact intervalIntegral.integral_mono_on hs hj hk (fun z _ =>
    bridge_upper (φ := fun s => f (y-s)) (fun _ => hp _) hg ha hd hr (y-z)
      |>.trans' (by rw [sub_sub_cancel]))

end DeGregorio.Line

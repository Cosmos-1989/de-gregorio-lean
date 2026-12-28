module
public import DeGregorio.SignClip

/-! # Bounding the positive order by the selected windows -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {ι : Type*} {X : ι → ℝ} {Z A : Finset ι} {f : ℝ → ℝ} {a b z r W : ℝ}

theorem residue_eq (hf : SmoothDatum f) (W a r : ℝ) :
    (∫ x in a..a+2*π, residue W (f x) (f (x+r)))/r^3 =
    Flux.mass (-f) r/r^3-soft W f r := by
  have hc := hf.1.continuous
  have hp : Function.Periodic (fun x => residue W (f x) (f (x+r))) (2*π) := by
    intro x
    dsimp only
    rw [hf.2,add_right_comm x (2*π),hf.2]
  have hi := Flux.pair_cont hc.neg r
  have hj := hit_cont hc W r
  have hk : Continuous (fun x => hit W f (-r) (x+r)) := by
    have := hit_cont hc W (-r)
    fun_prop
  have hl : Continuous (fun x => hit W f r x + hit W f (-r) (x+r)) := hj.add hk
  rw [hp.intervalIntegral_add_eq a 0,zero_add,Flux.mass,soft,← sub_div,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable _ _)
      (hl.intervalIntegrable _ _)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp [residue,hit,Flux.pair,up]

theorem capture_row (hf : SmoothDatum f) (h : Captures f X Z a W) (hw : 0 ≤ W)
    (hr : r ∈ Ioc (0:ℝ) π) :
    imbalance f r/r^3 ≤ soft W f r + ∑ i ∈ Z, through against f (X i) r := by
  have hc := hf.1.continuous
  have hi : Continuous (fun x => residue W (f x) (f (x+r))) := by
    unfold residue up clipped
    fun_prop
  have hj : Continuous (fun x => against (f x) (f (x+r))) := by
    unfold against; fun_prop
  have he := window_cover (Z:=Z) (X:=X) hi hj (fun _ => against_nn _ _)
    (le_add_of_nonneg_right (a:=a) two_pi_pos.le) hr.1 (fun x hx hh => by
      obtain ⟨ht,hl,hu⟩ := residue_pos hw hh
      exact ⟨ht,h x hx (x+r) ⟨lt_add_of_pos_right _ hr.1,add_le_add_right hr.2 _⟩ hl hu⟩)
  have hh := div_le_div_of_nonneg_right he (pow_nonneg hr.1.le 3)
  rw [residue_eq hf,Finset.sum_div] at hh
  rw [imbalance,sub_div]
  unfold through
  linarith only [hh,div_nonneg (Flux.mass_nonneg f r) (pow_nonneg hr.1.le 3)]

theorem imbalance_far (hf : SmoothDatum f) (hr : π ≤ r) :
    imbalance f r/r^3 ≤ trace f r/r^2 := by
  have hp := pi_pos.trans_le hr
  have ht := intervalIntegral.integral_mono_on two_pi_pos.le
    ((Flux.pair_cont hf.1.continuous.neg r).intervalIntegrable (μ:=volume) _ _)
    ((product_cont hf r).intervalIntegrable _ _) (fun x _ => by
      simp only [Flux.pair,Pi.neg_apply,neg_neg,productRow]
      exact mul_le_mul (max_le (neg_le_abs _) (abs_nonneg _))
        (max_le (le_abs_self _) (abs_nonneg _)) (le_max_right _ _) (abs_nonneg _))
  have he : imbalance f r ≤ trace f r :=
    (sub_le_self _ (Flux.mass_nonneg _ _)).trans ht
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ r^3)).trans ?_
  exact div_le_div_of_nonneg_left (trace_nn f r) (by positivity)
    (pow_le_pow_right₀ (by linarith only [hr,pi_gt_three] : 1 ≤ r) (by decide))

end DeGregorio.Crossing

module
public import DeGregorio.WindowCover

/-! # Isolating large sign changes without cutting the vorticity -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {ι : Type*} {X : ι → ℝ} {Z A : Finset ι} {f : ℝ → ℝ} {a b z r W : ℝ}

def against (a b : ℝ) := max (-a*b) 0
def residue (W f g : ℝ) := up f g - (clipped W f g+clipped W g f)

theorem against_nn (a b : ℝ) : 0 ≤ against a b := le_max_right _ _

theorem against_eq (a b : ℝ) : against a b = opp a b+same a b := by
  simp only [against,opp,same,neg_mul]
  rcases le_total 0 (a*b) with h|h
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,neg_add_cancel]
  rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,add_zero]

theorem against_cont : Continuous (Function.uncurry against) :=
  opp_cont.max continuous_const

theorem residue_pos (hw : 0 ≤ W) (h : 0 < residue W a b) :
    residue W a b ≤ against a b ∧ a < -W ∧ W < b := by
  have hu := clipped_nn hw a b
  have hv := clipped_nn hw b a
  have he : 0 < up a b := by unfold residue at h; linarith
  have ha : a < 0 := by
    by_contra! hn
    rw [up,max_eq_right (neg_nonpos.mpr hn),zero_mul] at he
    exact lt_irrefl _ he
  have hb : 0 < b := by
    by_contra! hn
    rw [up,max_eq_right hn,mul_zero] at he
    exact lt_irrefl _ he
  have hi : up a b = -a*b := by rw [up,max_eq_left (by linarith),max_eq_left hb.le]
  unfold residue at h ⊢
  rw [hi] at h ⊢
  refine ⟨(sub_le_self _ (add_nonneg hu hv)).trans (le_max_left _ _),?_,?_⟩
  · by_contra! hn
    have hk : -(a)*b ≤ clipped W b a := by
      rw [clipped,abs_of_pos hb]
      exact le_min ((show -a*b = -b*a by ring).le.trans (le_max_left _ _))
        (by rw [mul_comm b W]; exact mul_le_mul_of_nonneg_right (by linarith) hb.le)
    linarith
  by_contra! hn
  have hk : -a*b ≤ clipped W a b := by
    rw [clipped,abs_of_neg ha]
    exact le_min (le_max_left _ _) (mul_le_mul_of_nonneg_left hn (by linarith))
  linarith

theorem through_add (hf : Continuous f) (z r : ℝ) :
    through against f z r = through opp f z r + through same f z r := by
  have hc := hf.prodMk (hf.comp (continuous_id.add (continuous_const (y:=r))))
  have hi : Continuous (fun x => opp (f x) (f (x+r))) := opp_cont.comp hc
  have hj : Continuous (fun x => same (f x) (f (x+r))) := same_cont.comp hc
  simp only [through,against_eq,intervalIntegral.integral_add
    (hi.intervalIntegrable (μ:=volume) _ _) (hj.intervalIntegrable _ _),add_div]

theorem through_nn (f : ℝ → ℝ) (z : ℝ) (hr : 0 ≤ r) : 0 ≤ through against f z r :=
  div_nonneg (intervalIntegral.integral_nonneg (sub_le_self _ hr)
    (fun _ _ => against_nn _ _)) (pow_nonneg hr _)

end DeGregorio.Crossing

module
public import DeGregorio.GradientCost
public import DeGregorio.ProfileComparison

/-!
# Laplace costs away from the diagonal

After the diagonal has been set aside, taking absolute values
inside the two transforms bounds the cost by a positive kernel.
Keeping the extra factor 1/4 in the cubic term will give 44 as
a uniform constant for the sum with the two prescribed weights.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Mixed

def fee (f g : ℝ → ℝ) (k h : ℝ) := ∫ ξ in Ioi (0:ℝ), cost f g k h ξ
def bill (f g : ℝ → ℝ) (h : ℝ) :=
  8 * fee f g 3 h + (9-4*(99/100)) * fee f g 1 h

variable {f g : ℝ → ℝ} {k h : ℝ}

theorem amplitude_abs (f : ℝ → ℝ) (k : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    |amplitude f k ξ| ≤ amplitude (fun x => |f x|) k ξ := by
  rw [← norm_eq_abs,amplitude,amplitude]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [norm_eq_abs,abs_mul,abs_of_pos (show 0 < pulse k ξ (exp x) by unfold pulse; positivity)]

theorem fee_le (hf : Ray.Decay f) (hg : Ray.Decay g) (hk : 0 < k) (hh : 0 ≤ h) :
    fee f g k h ≤ rayForm (fun x => |f x|) (fun x => |g x|) k h := by
  have hi := exchange hf.cont.abs.measurable hg.cont.abs.measurable
    hf.integrable.abs hg.integrable.abs hk hh
  have hj := cost_integrable hf.cont.measurable hg.cont.measurable
    hf.integrable hg.integrable hk hh
  rw [fee,rayForm,hi.2]
  refine integral_mono_ae hj.integrable hi.1.integrable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hp : 0 < ξ := hξ
  have hx := amplitude_abs f k hp
  have hy := amplitude_abs g k hp
  refine div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hx (exp_pos _).le) hy (abs_nonneg _)
    (mul_nonneg (exp_pos _).le ((abs_nonneg _).trans hx))) ?_
  exact (mul_pos (Gamma_pos_of_pos hk) hp).le

theorem rayForm_one (f g : ℝ → ℝ) (h : ℝ) :
    rayForm f g 1 h = pairing f g (base h) := by
  simp only [rayForm,pairing,tensor,base,rpow_one]

theorem rayForm_three (f g : ℝ → ℝ) (h : ℝ) :
    rayForm f g 3 h = pairing f g (fun x y => base h x y ^ 3) := by
  simp only [rayForm,pairing,tensor,base,Real.rpow_ofNat]

theorem pair_formula (hf : Integrable f) (hg : Integrable g) (c : ℝ) (hh : 0 ≤ h) :
    pairing f g (comparison c h) = 8 * rayForm f g 3 h + (9-4*c)*rayForm f g 1 h := by
  have b := base_control hh
  unfold comparison
  rw [rayForm_one,rayForm_three,
    ((b.pow 3).scale 8).pair_add (b.scale (9-4*c)) hf hg,pair_scale,pair_scale]

theorem bill_le (hf : Ray.Decay f) (hg : Ray.Decay g) (hh : 0 ≤ h) :
    bill f g h ≤ (2 + (9-4*(99/100))) *
      pairing (fun x => |f x|) (fun x => |g x|) (base h) := by
  have he := fee_le hf hg (by norm_num : (0:ℝ) < 1) hh
  have hj := fee_le hf hg (by norm_num : (0:ℝ) < 3) hh
  rw [rayForm_one] at he
  rw [rayForm_three] at hj
  have hb := base_control hh
  have hk := pairing_mono hf.integrable.abs hg.integrable.abs
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (hb.pow 3) (hb.scale (1/4))
    (fun x y => by
      have hp := base_pos hh x y
      have hq : base h x y ≤ 1/2 := W_le_half (exp_pos x) (exp_pos y) hh
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hp.le hq 2).trans
        (by norm_num)) hp.le)
  rw [pair_scale] at hk
  unfold bill
  linarith only [he,hj,hk]

end DeGregorio.Mixed

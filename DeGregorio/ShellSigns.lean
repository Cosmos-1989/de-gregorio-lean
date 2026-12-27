module
public import DeGregorio.ShellTube

/-! # Reassembling the signs in the physical interaction -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

def pos (f : ℝ → ℝ) (r : ℝ) := max (f r) 0
def neg (f : ℝ → ℝ) (r : ℝ) := max (-f r) 0
def both (f g : ℝ → ℝ) (p : ℝ × ℝ) := max (f p.1 * g p.2) 0 / (p.1+p.2)^3

theorem split_signs (f g : ℝ → ℝ) (p : ℝ × ℝ) :
    both f g p = pair (pos f) (pos g) p + pair (neg g) (neg f) p.swap := by
  have he (x y : ℝ) : max (x*y) 0 = max x 0 * max y 0 + max (-y) 0 * max (-x) 0 := by
    rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
    · simp [max_eq_left hx,max_eq_left hy,max_eq_left (mul_nonneg hx hy),
        max_eq_right (neg_nonpos.mpr hx),max_eq_right (neg_nonpos.mpr hy)]
    · simp [max_eq_left hx,max_eq_right hy,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hx hy),
        max_eq_right (neg_nonpos.mpr hx)]
    · simp [max_eq_right hx,max_eq_left hy,max_eq_right (mul_nonpos_of_nonpos_of_nonneg hx hy),
        max_eq_right (neg_nonpos.mpr hy)]
    · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hx hy),max_eq_right hx,max_eq_right hy,
        max_eq_left (neg_nonneg.mpr hy),max_eq_left (neg_nonneg.mpr hx)]
      ring
  simp only [both,pair,pos,neg,Prod.fst_swap,Prod.snd_swap,he,add_div,add_comm p.2 p.1]

variable {f g : ℝ → ℝ} {K R P D N M : ℝ}

theorem signed_estimate (hp : Tube (pos f) (pos g) K R P D N M)
    (hn : Tube (neg g) (neg f) K R P D N M) {b : ℝ} (hb : 0 < b) :
    Integrable (both f g) quadrant ∧ (∫ p, both f g p ∂quadrant) ≤
      12*K^2*((1+M^2) + P*N/b + b^2*D) := by
  obtain ⟨hi,hu⟩ := hp.estimate hb
  obtain ⟨hj,hv⟩ := hn.estimate hb
  have he : both f g = fun p => pair (pos f) (pos g) p + pair (neg g) (neg f) p.swap :=
    funext (split_signs f g)
  rw [he]
  refine ⟨hi.add hj.swap,?_⟩
  rw [integral_add hi (show Integrable (fun p => pair (neg g) (neg f) p.swap) quadrant
    from hj.swap),integral_prod_swap]
  linarith only [hu,hv]

theorem mass_le_abs {k : ℝ → ℝ} (hf : Continuous f) (hk : Continuous k) {t : ℝ}
    (ht : 0 ≤ t) (he : ∀ x, k x ≤ |f x|) : mass k t ≤ mass (fun x => |f x|) t :=
  intervalIntegral.integral_mono_on ht (hk.intervalIntegrable _ _) (hf.abs.intervalIntegrable _ _)
    (fun t _ => he t)

theorem pos_cont (hf : Continuous f) : Continuous (pos f) := hf.max continuous_const
theorem neg_cont (hf : Continuous f) : Continuous (neg f) := hf.neg.max continuous_const
theorem pos_mass (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    mass (pos f) t ≤ mass (fun r => |f r|) t :=
  mass_le_abs hf (pos_cont hf) ht fun _ => max_le (le_abs_self _) (abs_nonneg _)
theorem neg_mass (hf : Continuous f) {t : ℝ} (ht : 0 ≤ t) :
    mass (neg f) t ≤ mass (fun r => |f r|) t :=
  mass_le_abs hf (neg_cont hf) ht fun _ => max_le (neg_le_abs _) (abs_nonneg _)

end DeGregorio.Shell

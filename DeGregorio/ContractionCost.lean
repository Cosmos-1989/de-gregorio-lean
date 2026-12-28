module
public import DeGregorio.MaterialTips
public import DeGregorio.FluxTime

/-! # Exact cancellation of the negative boundary flux -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux Flow

variable {w u X : Field} {T B R b : ℝ} {f v : ℝ → ℝ}

theorem total_contribution (h : RegularFlow w u X T) (p : Profile f B) (b : ℝ) :
    Summable (contribution u X T b f) ∧
    (∑' z, contribution u X T b f z) =
      (∫ t in (0:ℝ)..T, mainTerm f (down u X t)) - allowance f b := by
  have hs := summable_of_cont p (debit_cont h)
  have hl := p.squared.mul_left (2-log b)
  have hh := hl.add p.slopes.1
  have hv := hs.sub hh
  refine ⟨hv.div_const 6,?_⟩
  rw [sum_integral p (down_cont h)]
  unfold contribution
  rw [tsum_div_const,hs.tsum_sub hh,hl.tsum_add p.slopes.1,tsum_mul_left]
  unfold allowance mainTerm
  rw [show primitive (down u X) T = debit u X T by rfl]
  ring

theorem retained_energy (h : RegularFlow w u X T) (ht : T ≤ 1) (k : Fine R b)
    (p : Carried X T f v) (hf : Profile f B) (hb : 32*B*b ≤ 1)
    (hm : ∀ z, 0 < Flux.slope f z → Modulus u X T z R) :
    ordered v b + (∫ t in (0:ℝ)..T, mainTerm f (down u X t)) ≤ energy v + allowance f b := by
  have t := make_tips h ht k p hf hb hm
  obtain ⟨_,pv⟩ := profile_of_smooth p.final
  obtain ⟨hi,he⟩ := total_contribution h hf b
  have hl := t.energy_lower pv k.pos (by linarith only [pi_gt_three,k.cap])
    hf.squared (p.coefficient_eq h) hi (contribution_bound k.pos)
  rw [he] at hl
  linarith only [hl]

theorem allowance_le {S : ℝ} (p : Profile f B)
    (hs : (∑' z, Flux.slope f z) ≤ S) (hb : b ∈ Icc 0 1) :
    allowance f b ≤ ((2-log b)*S^2 + S)/6 := by
  have hn (z : ℝ) := (slope_bounds f z).1
  have hh := (tsum_nonneg hn).trans hs
  have he (z : ℝ) : Flux.slope f z ^2 ≤ S*Flux.slope f z := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((p.slopes.1.le_tsum z (fun y _ => hn y)).trans hs) (hn z)
  have hu := p.squared.tsum_le_tsum he (p.slopes.1.mul_left S)
  rw [tsum_mul_left] at hu
  have hl : 0 ≤ 2-log b := by linarith only [log_nonpos hb.1 hb.2]
  unfold allowance
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left (hu.trans ((mul_le_mul_of_nonneg_left hs hh).trans_eq
      (sq S).symm)) hl) hs) (by norm_num)

end DeGregorio.Material

module
public import DeGregorio.FlatOscillation
public import DeGregorio.Isolation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # A sequence of simple zeros converging to a flat zero -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace DeGregorio.Oscillation

def datum (x : ℝ) :=
  if cos x = 1 then 0 else (2 + sin x) * exp (-1 / (1 - cos x)) * sin (cot (x/2))

theorem datum_as_wave : datum = fun x => (2 + sin x) * wave 1 0 x := by
  funext x
  by_cases hx : cos x = 1
  · simp [datum,wave,envelope,gap,hx]
  have hpos := sub_pos.mpr (lt_of_le_of_ne (cos_le_one x) hx)
  simp [datum,wave,envelope,gap,hx,expNegInvGlue,hpos.not_ge,phase,neg_div,mul_assoc]

theorem datum_smooth : SmoothDatum datum := by
  constructor
  · rw [datum_as_wave]
    exact (contDiff_const.add contDiff_sin).mul (wave_smooth 1 0)
  intro x
  simp only [datum,cos_add_two_pi,sin_add_two_pi,cot_eq_cos_div_sin,
    show (x+2*π)/2 = x/2 + π by ring,cos_add_pi,sin_add_pi,neg_div_neg_eq]

def root (n : ℕ) := π - 2 * arctan (n*π)

theorem root_range {n : ℕ} (hn : 0 < n) : root n ∈ Ioo 0 π := by
  have ha : 0 < arctan (n*π) := arctan_pos.mpr (by positivity)
  unfold root
  constructor <;> linarith [arctan_lt_pi_div_two (n*π)]

theorem root_decreases : StrictAnti root := by
  intro i j hij
  have h := arctan_strictMono (mul_lt_mul_of_pos_right
    (show (i:ℝ) < j by exact_mod_cast hij) pi_pos)
  unfold root
  linarith

theorem root_limit : Tendsto root atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)*π) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ha
  have ht := (tendsto_const_nhds (x:=π)).sub (h.const_mul 2)
  rw [show π - 2 * (π/2) = 0 by ring] at ht
  exact ht

theorem root_phase (n : ℕ) : phase (root n) = n*π := by
  rw [phase,cot_eq_cos_div_sin,root,
    show (π-2*arctan (n*π))/2 = π/2 - arctan (n*π) by ring,
    cos_pi_div_two_sub,sin_pi_div_two_sub,← tan_eq_sin_div_cos,tan_arctan]

theorem root_zero (n : ℕ) : datum (root n) = 0 := by
  simp [datum_as_wave,wave,root_phase,sin_nat_mul_pi]

theorem root_simple {n : ℕ} (hn : 0 < n) : deriv datum (root n) ≠ 0 := by
  have hr := root_range hn
  have hg : 0 < gap (root n) := by
    rw [gap_eq]
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < root n/2 by linarith [hr.1])
      (by linarith [hr.2,pi_pos])
    positivity
  have hp : 0 < 2 + sin (root n) := by linarith [neg_one_le_sin (root n)]
  have hy : 0 < envelope Polynomial.X (root n) := by
    simpa only [envelope,Polynomial.eval_X] using
      mul_pos (inv_pos.mpr hg) (expNegInvGlue.pos_of_pos hg)
  have hd := ((hasDerivAt_sin (root n)).const_add 2).fun_mul (wave_deriv 1 0 (root n))
  rw [datum_as_wave,hd.deriv]
  simp only [wave,root_phase,add_zero,sin_nat_mul_pi,mul_zero,zero_mul,zero_add,mul_one,
    sin_add_pi_div_two,cos_nat_mul_pi,zero_sub]
  exact mul_ne_zero hp.ne' (neg_ne_zero.mpr (mul_ne_zero hy.ne' (pow_ne_zero _ (by norm_num))))

theorem flat_of_sequence {f z : ℝ → ℝ} (hf : SmoothDatum f) (hz : Continuous z)
    (hs : StrictMono z) (h : ∀ n, f (z (root n)) = 0) : Flat.Vanishes f (z 0) := by
  have ht := (hz.tendsto 0).comp root_limit
  have h₀ : f (z 0) = 0 := tendsto_nhds_unique
    ((hf.1.continuous.tendsto _).comp ht) (tendsto_const_nhds.congr fun n => (h n).symm)
  apply accumulation_flat hf h₀
  intro hi
  obtain ⟨n,he,hn⟩ := ((ht.eventually hi.2).and (eventually_gt_atTop 0)).exists
  exact (hs (root_range hn).1).ne (he (h n)).symm

end DeGregorio.Oscillation

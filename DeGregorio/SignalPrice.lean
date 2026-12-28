module
public import DeGregorio.TotalActivity

/-! # A single accounting estimate for the two uses of the full moments -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def expense (f : ℝ → ℝ) (c : ℝ) (Z : Finset ℝ) (K W M : ℝ) :=
  boundaryCost f c Z + multiplicity Z*(64*K*W + 2*M)

def allowance (f : ℝ → ℝ) (c : ℝ) (Z : Finset ℝ) (K W M B : ℝ) :=
  (2*margin (supNorm (deriv f)) K Z + expense f c Z K W M + multiplicity Z*B)/gap

variable {f : ℝ → ℝ} {Z : Finset ℝ} {K W M B R P : ℝ}

theorem margin_nn (hf : SmoothDatum f) (hk : 1 ≤ K) (Z : Finset ℝ) :
    0 ≤ margin (supNorm (deriv f)) K Z := by
  have h₀ := zero_lt_one.trans_le hk
  have h₁ := sup_nonneg hf.derivative
  unfold margin factor
  positivity

theorem expense_nn (hf : SmoothDatum f) (hk : 1 ≤ K) (hw : 1 ≤ W) (hm : 0 ≤ M)
    (c : ℝ) (Z : Finset ℝ) : 0 ≤ expense f c Z K W M := by
  have h₀ := zero_lt_one.trans_le hk
  have h₁ := zero_lt_one.trans_le hw
  exact add_nonneg (boundaryCost_nn hf c Z) (mul_nonneg (multiplicity_nn _) (by positivity))

theorem allowance_nn (hf : SmoothDatum f) (hk : 1 ≤ K) (hw : 1 ≤ W)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (c : ℝ) (Z : Finset ℝ) : 0 ≤ allowance f c Z K W M B :=
  div_nonneg (add_nonneg (add_nonneg (mul_nonneg two_pos.le (margin_nn hf hk _))
    (expense_nn hf hk hw hm _ _)) (mul_nonneg (multiplicity_nn _) hb)) gap_pos.le

theorem level_scale (hr : 1 ≤ R) (hp : R*L R ≤ P) : R ≤ P :=
  (le_mul_of_one_le_right (zero_le_one.trans hr)
    (show 1 ≤ L R from le_add_of_nonneg_right (log_nonneg hr))).trans hp

theorem price_scale {c a E : ℝ} (hf : SmoothDatum f) (hk : 1 ≤ K) (hw : 1 ≤ W)
    (hr : 1 ≤ R) (hp : R*L R ≤ P) (hm : a ≤ M*P) (Z : Finset ℝ) :
    boundaryCost f c Z*R + multiplicity Z*(overhead K W R+2*a+E) ≤
      expense f c Z K W M*P + multiplicity Z*E := by
  have h₀ := zero_lt_one.trans_le hk
  have h₁ := zero_lt_one.trans_le hw
  have hi := mul_le_mul_of_nonneg_left (level_scale hr hp) (boundaryCost_nn hf c Z)
  have he : overhead K W R + 2*a ≤ (64*K*W+2*M)*P := by
    unfold overhead
    linarith only [hm,mul_le_mul_of_nonneg_left hp (show 0 ≤ 64*K*W by positivity)]
  unfold expense
  linarith only [hi,mul_le_mul_of_nonneg_left he (multiplicity_nn Z)]

end DeGregorio.Crossing

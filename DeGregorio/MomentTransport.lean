module
public import DeGregorio.MomentEdges
public import DeGregorio.CorrelationIdentity

/-!
# Integration by parts on a single ray

After removing the transport derivative, the boundary at zero gives
exactly one product of the vorticity slope and the strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment

theorem finite_transport {f U : ℝ → ℝ} (hf : SmoothDatum f) (hu : SmoothDatum U)
    (hz : f 0 = 0) (hU : U 0 = 0) :
    finite (transport f U) =
      deriv f 0 * deriv U 0 + 2 * ∫ r in Ioi (0:ℝ), work f U r := by
  have hi := (work_int hf hu hz hU).integrable.const_mul 2
  have hj := (residual_int (transport_data hf hu)).integrable
  have hk : IntegrableOn (fun r => 2 * work f U r - residual (transport f U) r) (Ioi 0) :=
    hi.sub hj
  have he : (∫ r in Ioi (0:ℝ), 2 * work f U r - residual (transport f U) r) =
      0 - deriv f 0 * deriv U 0 := by
    apply tendsto_nhds_unique (Fisher.middle_limit hk)
    refine (edge_limit hf hu hz hU).congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    have hx := inv_pos.mpr (zero_lt_one.trans_le hb)
    have hy := (inv_le_one_of_one_le₀ hb).trans hb
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hy]
      exact fun r hr => edge_deriv hf hu hz hU (hx.trans_le hr.1)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (hk.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx.le)))
  rw [integral_sub hi hj,integral_const_mul] at he
  unfold finite
  linarith only [he]

end DeGregorio.Moment

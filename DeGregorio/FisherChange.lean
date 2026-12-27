module
public import DeGregorio.ArcIncrement
public import DeGregorio.RootSum

/-! # A change of variables formula for the full Fisher finite part -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.RegularFlow
open Fisher Flow

variable {w u X : Field} {T c : ℝ} (h : RegularFlow w u X T)
include h

theorem logJac_periodic (x : ℝ) : logJac X T (x+2*π) = logJac X T x := by
  rw [logJac,logJac,h.jac_exp,h.jac_exp]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le h.time]
  intro s hs
  dsimp only
  rw [(h.shrink hs).lift,h.final.pu.space s]

theorem rootSum_transport {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    rootSum (w T) (X T c) g = rootSum (w 0) c (fun v => g (X T v)) := by
  have ht := (h.arcEquiv c).hasSum_iff.mpr (left_hasSum h.profile_final hg (X T c))
  have hv := left_hasSum h.profile_initial (hg.comp (h.final.smooth.space T).continuous) c
  apply HasSum.unique ht
  apply hv.congr_fun
  intro z
  change |deriv (w T) (X T z.val.1)| * g (X T z.val.1) =
    |deriv (w 0) z.val.1| * g (X T z.val.1)
  rw [h.root_slope z.property.1.left]

theorem information_change (hc : w 0 c = 0) :
    information (w T) (X T c) - information (w 0) c =
      (∫ v in c..(c+2*π), bulk w X T v) + 2*rootSum (w 0) c (logJac X T) := by
  have hi := (summable_abs_iff.mp (parts_sum h.profile_initial c)).hasSum
  have hj := (h.arcEquiv c).hasSum_iff.mpr
    (summable_abs_iff.mp (parts_sum h.profile_final (X T c))).hasSum
  have hb := sum_integrals h.profile_initial.1.continuous h.profile_initial.2 hc
    (h.bulk_cont.intervalIntegrable c (c+2*π)) (fun x hx => by simp [bulk,hx])
  have hg : Continuous (logJac X T) := continuous_iff_continuousAt.mpr
    fun x => (h.log_deriv x).continuousAt
  have hl := left_hasSum h.profile_initial hg c
  have hr := right_hasSum h.profile_initial hc hg (h.logJac_periodic c)
  rw [two_mul (rootSum _ _ _),← add_assoc _ (rootSum _ _ _) (rootSum _ _ _)]
  apply HasSum.unique (hj.sub hi)
  exact ((hb.add hl).add hr).congr_fun (fun z => h.arc_increment z.property.1)

end DeGregorio.RegularFlow

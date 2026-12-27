module
public import DeGregorio.PrincipalCalculus
public import DeGregorio.LogPotential

/-!
# A common cutoff for strain and velocity

The pole and its logarithmic primitive must be truncated coherently.
Only a compact piece of the logarithm needs to be restored. Removing
it before taking the principal value keeps the tails combined.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment
open Line Ray

def logPiece (f φ : ℝ → ℝ) (x s : ℝ) :=
  (f s * φ (0-s) - f s * φ (x-s)) / x^3

def localLog (f φ : ℝ → ℝ) (x : ℝ) :=
  (Ioc (0:ℝ) (|x|+1)).indicator (logPiece f φ x)

def raw (f : ℝ → ℝ) (x s : ℝ) :=
  f s * (x-s)⁻¹ / x^2 + logPiece f log x s

def chopped (f : ℝ → ℝ) (x a s : ℝ) :=
  f s * pole a (x-s) / x^2 + logPiece f (capped a) x s

variable {f : ℝ → ℝ} {x a : ℝ}

theorem log_integral {φ : ℝ → ℝ}
    (hi : ∀ y, IntervalIntegrable (fun z => f z * φ (y-z)) volume 0 (|x|+1)) :
    Integrable (localLog f φ x) ∧
    (∫ s, localLog f φ x s) =
      ((∫ s in (0:ℝ)..(|x|+1), f s * φ (0-s)) -
       (∫ s in (0:ℝ)..(|x|+1), f s * φ (x-s))) / x^3 := by
  have hx : 0 ≤ |x|+1 := by positivity
  unfold localLog logPiece
  rw [integrable_indicator_iff measurableSet_Ioc,integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hx]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp
    (((hi 0).sub (hi x)).div_const _),?_⟩
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub (hi 0) (hi x)]

theorem local_support (f φ : ℝ → ℝ) (x : ℝ) :
    (∫ s in Ioi (0:ℝ), localLog f φ x s) = ∫ s, localLog f φ x s := by
  rw [localLog,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self,integral_indicator measurableSet_Ioc]

theorem local_int (hf : Continuous f) (x : ℝ) : Integrable (localLog f log x) :=
  (log_integral (fun y => log_int hf y _ _)).1

theorem capped_int (hf : Continuous f) (ha : 0 < a) (x : ℝ) :
    Integrable (localLog f (capped a) x) :=
  (log_integral (fun _ => (hf.mul ((capped_cont ha).comp
    (continuous_const.sub continuous_id))).intervalIntegrable _ _)).1

theorem restore (hf : Continuous f) (x : ℝ) :
    Tendsto (fun a => ∫ s in Ioi (0:ℝ), localLog f (capped a) x s)
      (𝓝[>] 0) (𝓝 (∫ s in Ioi (0:ℝ), localLog f log x s)) := by
  have hx : 0 ≤ |x|+1 := by positivity
  simp only [local_support]
  rw [(log_integral (fun y => log_int hf y _ _)).2]
  apply (((cutPot_limit hf hx 0).sub (cutPot_limit hf hx x)).div_const (x^3)).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (log_integral (fun _ => (hf.mul ((capped_cont ha).comp
    (continuous_const.sub continuous_id))).intervalIntegrable _ _)).2.symm

end DeGregorio.Moment

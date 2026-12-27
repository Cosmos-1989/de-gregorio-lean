module
public import DeGregorio.ChoppedLimit
public import DeGregorio.BracketLimit
public import DeGregorio.OuterModulus

/-!
# One source window for the material moment

The outer window is centered at its right observation point. Its
two ends go to infinity at the same rate. This retains the correct
normalization of the periodic strain for data of arbitrary mean.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment
open Line

def endpoint (Q : ℝ → ℝ) (r : ℝ) :=
  (Q r - (∫ t in (0:ℝ)..r, Q t)/r) / r^2

def flipped (f : ℝ → ℝ) (s : ℝ) := -f (-s)

variable {f : ℝ → ℝ} {r a b P : ℝ}

theorem endpoint_eq (Q : ℝ → ℝ) (r : ℝ) :
    endpoint Q r = (Flux.bracket Q (r-r) r + Q r - Q 0) / 2 / r^2 := by
  rw [endpoint,Flux.bracket,sub_self,zero_add]
  ring

theorem endpoint_large (hf : Flux.Test f P) (ha : 0 < a) (hr : 0 < r) :
    Tendsto (fun b => endpoint (window f (r-b) (r+b) a) r) atTop
      (𝓝 (endpoint (innerCut f a) r)) := by
  simp only [endpoint_eq,innerCut]
  have hi := hf.bracket_large ha hr r
  have hx {x : ℝ} (ht : x ∈ Icc (r-r) r) :
      Tendsto (fun b => window f (r-b) (r+b) a x) atTop
        (𝓝 (transform f x - band f a x)) := by
    have hm : Tendsto (fun b : ℝ => (4*P*r+tailCost P)/b) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
    filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (2*r)] with b hb hc
    exact hf.window_error ha hb hc ht
  have hj := hx (show r ∈ Icc (r-r) r by rw [sub_self]; exact ⟨hr.le,le_rfl⟩)
  have hk := hx (show (0:ℝ) ∈ Icc (r-r) r by rw [sub_self]; exact ⟨le_rfl,hr.le⟩)
  exact (((hi.add hj).sub hk).div_const _).div_const _

theorem endpoint_small (hf : Flux.Test f P) (hr : 0 < r) :
    Tendsto (fun a => endpoint (innerCut f a) r) (𝓝[>] 0)
      (𝓝 (endpoint (transform f) r)) := by
  simp only [endpoint_eq]
  have hi := hf.bracket_small hr r
  have he (t : ℝ) : Tendsto (fun a => innerCut f a t) (𝓝[>] 0) (𝓝 (transform f t)) := by
    simpa only [innerCut,sub_zero] using
      (tendsto_const_nhds (x := transform f t) |>.sub (hf.regular.band_small t))
  exact (((hi.add (he r)).sub (he 0)).div_const _).div_const _

theorem clipped_int (hf : Continuous f) (ha : 0 < a) (x l b : ℝ) :
    IntervalIntegrable (fun s => f s * capped a (x-s)) volume l b :=
  (hf.mul ((capped_cont ha).comp (continuous_const.sub continuous_id))).intervalIntegrable l b

theorem chopped_interval (hf : Continuous f) (ha : 0 < a) (x l b : ℝ) :
    IntervalIntegrable (chopped f x a) volume l b :=
  ((window_int hf ha x).div_const _).add
    (((clipped_int hf ha 0 l b).sub (clipped_int hf ha x l b)).div_const _)

theorem window_endpoint (hf : Continuous f) (ha : 0 < a) (hr : 0 < r) (hb : 0 ≤ b) :
    endpoint (window f (r-b) (r+b) a) r =
      ∫ s in (r-b)..(r+b), chopped f r a s := by
  unfold chopped logPiece
  rw [endpoint,window_primitive hf (by linarith) ha hr.le,
    intervalIntegral.integral_add ((window_int hf ha r).div_const _)
      (((clipped_int hf ha 0 _ _).sub (clipped_int hf ha r _ _)).div_const _)]
  simp only [intervalIntegral.integral_div,intervalIntegral.integral_sub
    (clipped_int hf ha 0 _ _) (clipped_int hf ha r _ _),window,cutPot]
  ring

theorem chop_flip (f : ℝ → ℝ) (x a s : ℝ) :
    chopped f x a (-s) = chopped (flipped f) (-x) a s := by
  unfold chopped logPiece flipped
  rw [show -x-s = -(x- -s) by ring,pole_odd]
  simp only [capped,abs_neg,zero_sub,neg_neg]
  ring

end DeGregorio.Moment

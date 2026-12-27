module
public import DeGregorio.WindowDisplacement

/-! # Successive removal of the large and small cutoffs in a bracket -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flux
namespace Line

theorem window_meas {f : ℝ → ℝ} (hf : Continuous f) {l b : ℝ} (hb : l ≤ b) (a : ℝ) :
    Measurable (window f l b a) := by
  have hm : Measurable (fun p : ℝ × ℝ => f p.2 * pole a (p.1-p.2)) :=
    (hf.measurable.comp measurable_snd).mul ((pole_meas a).comp (measurable_fst.sub measurable_snd))
  unfold window
  simp only [intervalIntegral.integral_of_le hb]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem bracket_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Q : ι → ℝ → ℝ} {g : ℝ → ℝ} {δ : ι → ℝ} {x r : ℝ} (hr : 0 < r)
    (hg : Continuous g) (hm : ∀ᶠ b in l, Measurable (Q b))
    (ht : Tendsto δ l (𝓝 0))
    (hb : ∀ᶠ b in l, ∀ t ∈ Icc x (x+r), |Q b t - g t| ≤ δ b) :
    Tendsto (fun b => bracket (Q b) x r) l (𝓝 (bracket g x r)) := by
  have hx := le_add_of_nonneg_right (a := x) hr.le
  have hs (t : ℝ) (h : t ∈ Icc x (x+r)) : Tendsto (fun b => Q b t) l (𝓝 (g t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hb.mono fun _ h' => h' t h) ht
  have he : Tendsto (fun b => ∫ t in x..x+r, Q b t) l (𝓝 (∫ t in x..x+r, g t)) := by
    simp only [intervalIntegral.integral_of_le hx]
    refine tendsto_integral_filter_of_dominated_convergence (fun t => |g t|+1)
      (hm.mono fun _ h => h.aestronglyMeasurable) ?_
      (((hg.abs.add continuous_const).integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_
    · filter_upwards [hb,ht.eventually (gt_mem_nhds zero_lt_one)] with b hv hu
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hw
      have hl := (abs_add_le _ _).trans (add_le_add
        ((hv t (Ioc_subset_Icc_self hw)).trans hu.le) (le_refl |g t|))
      rw [sub_add_cancel,add_comm] at hl
      exact hl
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hw
    exact hs t (Ioc_subset_Icc_self hw)
  exact ((hs x (left_mem_Icc.mpr hx)).add (hs _ (right_mem_Icc.mpr hx))).sub
    (he.const_mul (2/r))

def innerCut (f : ℝ → ℝ) (a t : ℝ) := transform f t - band f a t

end Line

open Line
namespace Flux.Test
variable {f : ℝ → ℝ} {P : ℝ} (h : Test f P)
include h

theorem bracket_large {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    Tendsto (fun b => bracket (window f (y-b) (y+b) a) (y-r) r) atTop
      (𝓝 (bracket (innerCut f a) (y-r) r)) := by
  have ht : Tendsto (fun b : ℝ => (4*P*r+tailCost P)/b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply bracket_limit hr (h.transform_cont.sub (h.regular.band_cont ha.le)) _ ht
  · filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (2*r)] with b hb hc
    intro t hp
    rw [sub_add_cancel] at hp
    exact h.window_error ha hb hc hp
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact window_meas h.cont (by linarith) _

theorem bracket_small {r : ℝ} (hr : 0 < r) (y : ℝ) :
    Tendsto (fun a => bracket (innerCut f a) (y-r) r) (𝓝[>] 0)
      (𝓝 (bracket (transform f) (y-r) r)) := by
  have ht := (tendsto_id.mono_left (nhdsWithin_le_nhds (a := 0) (s := Ioi (0:ℝ)))).const_mul
    (2*P)
  rw [mul_zero] at ht
  apply bracket_limit hr h.transform_cont _ ht
  · filter_upwards [self_mem_nhdsWithin] with a ha
    intro t _
    rw [innerCut,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact h.regular.band_bound t (mem_Ioi.mp ha).le
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (h.transform_cont.sub (h.regular.band_cont (mem_Ioi.mp ha).le)).measurable

end Flux.Test
end DeGregorio

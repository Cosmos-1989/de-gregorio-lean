module
public import DeGregorio.InsertLabel
public import DeGregorio.ContractionCost

/-! # The gap creates no downward flux -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


open scoped ContDiff

variable {f : ℝ → ℝ} {z l x b B : ℝ}

theorem keep_smooth (z l : ℝ) : ContDiff ℝ ∞ (keep z l) :=
  contDiff_const.sub (cut_smooth z (4*l))

theorem flat_factor {F G : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (hh : ∀ y, 0 ≤ G y) (hz : G x = 0) :
    deriv (fun y => F y * G y) x = 0 := by
  have hm : IsLocalMin G x := Eventually.of_forall fun y => hz.trans_le (hh y)
  have hd := (contDiff_infty_iff_deriv.mp hf).1 x
  have he := (contDiff_infty_iff_deriv.mp hg).1 x
  rw [(hd.hasDerivAt.fun_mul he.hasDerivAt).deriv,hz,hm.deriv_eq_zero,mul_zero,mul_zero,add_zero]

theorem shift {g : ℝ → ℝ} (hp : Function.Periodic g (2*π)) (z x : ℝ) :
    g (wrap z x) = g x := by
  obtain ⟨_,n,hn⟩ := wrap_info z x
  exact ((hp.zsmul n) _).symm.trans (congrArg g hn.symm)

namespace Gap
variable (g : Gap f z l)
include g

theorem center_deriv : deriv (insertAt f z l) z = 1 := by
  have he : insertAt f z l =ᶠ[𝓝 z] (fun x => x-z) := by
    filter_upwards [Metric.ball_mem_nhds z g.pos] with x hx
    exact g.center (by simpa [Metric.mem_ball,Real.dist_eq] using (le_of_lt (Metric.mem_ball.mp hx)))
  exact he.deriv_eq.trans (((hasDerivAt_id' z).sub_const z).deriv)

theorem inside_deriv (hx : |x-z| ≤ 8*l) (hz : insertAt f z l x = 0) :
    0 ≤ deriv (insertAt f z l) x := by
  rcases eq_or_ne x z with rfl|hn
  · rw [g.center_deriv]
    exact zero_le_one
  rcases lt_or_ge |x-z| (3*l) with hh|hh
  · have he : insertAt f z l =ᶠ[𝓝 x] (fun y => (y-z)*cut z l y) := by
      filter_upwards [(isOpen_lt (continuous_id.sub (continuous_const (y:=z))).abs
        (continuous_const (y:=4*l))).mem_nhds (show |x-z| < 4*l by linarith only [hh,g.pos])]
        with y hy
      exact g.inside (le_of_lt hy)
    rw [he.eq_of_nhds] at hz
    rw [he.deriv_eq,flat_factor (F:=fun y => y-z) (contDiff_id.sub contDiff_const)
      (cut_smooth z l) (fun y => (cut_mem z l y).1)
      ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn))]
  have he : insertAt f z l =ᶠ[𝓝 x] (fun y => f y * keep z l y) := by
    filter_upwards [g.in_chart (show |x-z| < 4 by linarith only [hx,g.small]),
      (isOpen_lt (continuous_const (y:=2*l)) (continuous_id.sub (continuous_const (y:=z))).abs).mem_nhds
        (show 2*l < |x-z| by linarith only [hh,g.pos])] with y hy hs
    change 2*l < |y-z| at hs
    rw [hy,raw,cut_zero g.pos (le_of_lt hs),mul_zero,add_zero]
  have hx' : f x ≠ 0 := fun h => hn (g.isolated x (by linarith only [g.pos,hx]) h)
  rw [he.eq_of_nhds] at hz
  rw [he.deriv_eq,flat_factor g.data.1 (keep_smooth z l)
    (fun y => (keep_mem z l y).1) ((mul_eq_zero.mp hz).resolve_left hx')]

theorem unchanged (hx : 8*l < |x-z|) (hs : |x-z| < 4) :
    insertAt f z l =ᶠ[𝓝 x] f := by
  filter_upwards [g.in_chart hs,
    (isOpen_lt (continuous_const (y:=8*l))
      (continuous_id.sub (continuous_const (y:=z))).abs).mem_nhds hx] with y hy hv
  change 8*l < |y-z| at hv
  rw [hy,raw_edge g.pos (le_of_lt hv)]

theorem slope_eq (x : ℝ) : Flux.slope (insertAt f z l) x = Flux.slope f x := by
  have hm := (wrap_info z x).1.trans_lt pi_lt_four
  unfold Flux.slope
  rw [← shift g.smooth.2 z x,← shift g.data.2 z x,
    ← shift g.smooth.derivative.2 z x,← shift g.data.derivative.2 z x]
  rcases le_or_gt |wrap z x-z| (8*l) with hh|hh
  · have ha : (if x ∈ Ico 0 (2*π) ∧ f (wrap z x) = 0 then max (-deriv f (wrap z x)) 0 else 0) = 0 := by
      split
      · rename_i h
        rw [g.isolated _ (by linarith only [hh,g.pos]) h.2,g.horizontal,neg_zero,max_self]
      rfl
    rw [ha]
    split
    · rename_i h
      exact max_eq_right (neg_nonpos.mpr (g.inside_deriv hh h.2))
    rfl
  rw [(g.unchanged hh hm).eq_of_nhds,← (g.unchanged hh hm).deriv_eq]

theorem far_from_tips (hb : b ≤ l) (hx : 0 < Flux.slope f x)
    {y : ℝ} (hy : |y-x| ≤ 2*b) : 8*l ≤ |wrap z y-z| := by
  obtain ⟨_,ha,hd⟩ := slope_positive hx
  by_contra! he
  obtain ⟨_,n,hn⟩ := wrap_info z y
  have hi : |x-n • (2*π)-z| ≤ 32*l := by
    have hh := abs_sub_le (x-n • (2*π)) (wrap z y) z
    rw [show x-n • (2*π)-wrap z y = x-y by linarith only [hn],abs_sub_comm x] at hh
    linarith only [he,hh,hy,g.pos,hb]
  have hh := g.isolated _ hi (((g.data.2.zsmul n).sub_eq x).trans ha)
  have hu := (g.data.derivative.2.zsmul n).sub_eq x
  rw [hh,g.horizontal,hd] at hu
  linarith

end Gap
end DeGregorio.Material

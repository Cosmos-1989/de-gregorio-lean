module
public import DeGregorio.ShellFlow

/-! # Rough and improved powers for a moving center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Flow StrainTime


namespace Trial
variable {w u X : Field} {z T K R : ℝ} {d D V : ℝ → ℝ} {B C : ℝ}
  (h : Trial w u X z T K R d D)
include h

theorem rough (hx : 1 ≤ B) (hc : 1 ≤ C)
    (ht : along X (dx u) z 0 + overhead (Fourier.mean (w 0))*T ≤ C)
    (hq : (∫ s in (0:ℝ)..T, along X (dx u) z s) ≤ C*B^54)
    (hf : (∫ s in (0:ℝ)..T, baseline w s) ≤ C*B^54)
    (hd : (∫ s in (0:ℝ)..T, D s) ≤ C*B^54)
    (hs : ∀ s ∈ Icc 0 T, Test (w s) (X s z) K R (d s) (D s) (B^135/along X (dx u) z s)) :
    (∫ s in (0:ℝ)..T, source w (location X z) s) ≤ 12*K^2*(2*C+2*C)*B^144 := by
  have hh := h.curve
  have hn (t : ℝ) (he : t ∈ Icc 0 T) : 0 < B^135/along X (dx u) z t :=
    div_pos (pow_pos (zero_lt_one.trans_le hx) _) (hh.positive _ he)
  have hi := h.integrable (N:=fun t => B^135/along X (dx u) z t)
    (continuousOn_const.div hh.continuous (fun _ he => (hh.positive _ he).ne')) hn hs
  exact rough_gain hh hx hc (by positivity) ht hq hi
    ((baseline_cont h.flow.final.hw).intervalIntegrable _ _) h.energy hf hd (h.point hn hs)

theorem improved (hx : 1 ≤ B) (hc : 1 ≤ C)
    (ht : along X (dx u) z 0 + overhead (Fourier.mean (w 0))*T ≤ C)
    (hl : price (Fourier.mean (w 0)) T R ≤ C)
    (hq : (∫ s in (0:ℝ)..T, along X (dx u) z s) ≤ C*B^54)
    (hp : (∫ s in (0:ℝ)..T, (along X (dx u) z s)^2) ≤ C*B^108)
    (hr : ∀ s ∈ Icc 0 T, along X (dx u) z s ≤ R)
    (hv : ContinuousOn V (Icc 0 T)) (hn : ∀ s ∈ Icc 0 T, 0 ≤ V s)
    (hu : (∫ s in (0:ℝ)..T, V s) ≤ C*B^144)
    (hf : (∫ s in (0:ℝ)..T, baseline w s) ≤ C*B^54)
    (hd : (∫ s in (0:ℝ)..T, D s) ≤ C*B^54)
    (hs : ∀ s ∈ Icc 0 T, Test (w s) (X s z) K R (d s) (D s)
      (inverseScale B (along X (dx u) z) V s)) :
    (∫ s in (0:ℝ)..T, source w (location X z) s) ≤ 12*K^2*(2*C+(6*C+C^2))*B^134 := by
  have hh := h.curve
  have he (t : ℝ) (h' : t ∈ Icc 0 T) : 0 < inverseScale B (along X (dx u) z) V t :=
    zero_lt_one.trans_le (scale_bounds hx (hh.active t h') (hh.history_ge hn t h')).1
  have hi := h.integrable (hh.scale_cont hv B) he hs
  exact improved_gain hh hv hn hr hx hc (by positivity) ht hl hq hp hu hi
    ((baseline_cont h.flow.final.hw).intervalIntegrable _ _) h.energy hf hd (h.point he hs)

end Trial
end DeGregorio.Shell

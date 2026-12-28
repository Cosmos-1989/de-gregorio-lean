module
public import DeGregorio.OpenStrip
public import DeGregorio.FourierShift

/-! # Translation by an arbitrary smooth path

In coordinates x + c(t), the velocity loses c'(t). The derivative in
space retains its full multiplier identity, including at frequency zero. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace DeGregorio.Gauge
open Fourier

def move (c : ℝ → ℝ) (w : Field) : Field := fun t x => w t (x+c t)

def speed (c : ℝ → ℝ) (u : Field) : Field := fun t x => u t (x+c t) - deriv c t

variable {w u : Field} {c : ℝ → ℝ} {t : ℝ}

theorem smooth_move (hw : Smooth w) (hc : ContDiff ℝ ∞ c) : Smooth (move c w) :=
  ContDiff.comp (f := fun a : ℝ × ℝ => (a.1,a.2+c a.1)) hw
    (contDiff_fst.prodMk (contDiff_snd.add (hc.comp contDiff_fst)))

theorem smooth_speed (hu : Smooth u) (hc : ContDiff ℝ ∞ c) : Smooth (speed c u) :=
  ContDiff.sub (smooth_move hu hc) ((contDiff_infty_iff_deriv.mp hc).2.comp contDiff_fst)

theorem periodic_move (pw : Periodic w) (c : ℝ → ℝ) : Periodic (move c w) := by
  intro s x
  rw [move,move,add_right_comm,pw]

theorem periodic_speed (pu : Periodic u) (c : ℝ → ℝ) : Periodic (speed c u) :=
  fun s x => congrArg (· - deriv c s) (periodic_move pu c s x)

theorem move_x (c : ℝ → ℝ) (w : Field) : dx (move c w) = move c (dx w) :=
  funext fun s => funext fun x => deriv_comp_add_const (w s) (c s) x

theorem speed_x (c : ℝ → ℝ) (u : Field) : dx (speed c u) = move c (dx u) := by
  funext s x
  change deriv (fun y => u s (y+c s) - deriv c s) x = deriv (u s) (x+c s)
  rw [deriv_sub_const,deriv_comp_add_const]

theorem move_t (hw : Smooth w) (hc : ContDiff ℝ ∞ c) (s x : ℝ) :
    dt (move c w) s x = dt w s (x+c s) + deriv c s * dx w s (x+c s) := by
  have hd := ((contDiff_infty_iff_deriv.mp hc).1 s).hasDerivAt.const_add x
  exact (hw.particle (u:=fun τ _ => deriv c τ) (X:=fun τ => x+c τ) hd).deriv

theorem transport (h : EvolvesAt w u t) (hc : ContDiff ℝ ∞ c) :
    EvolvesAt (move c w) (speed c u) t := by
  refine ⟨smooth_move h.hw hc,smooth_speed h.hu hc,periodic_move h.pw c,
    periodic_speed h.pu c,?_,?_⟩
  · filter_upwards [h.strain] with s hs
    intro n
    rw [speed_x]
    change coeff (fun x => dx u s (x+c s)) n =
      hilbertSymbol n * coeff (fun x => w s (x+c s)) n
    rw [coeff_translate (h.pu.space s),coeff_translate (h.pw s),hs n]
    ring
  · intro x
    rw [material,move_t h.hw hc,move_x,speed_x]
    simp only [speed,move]
    rw [← h.equation,material]
    ring

end DeGregorio.Gauge

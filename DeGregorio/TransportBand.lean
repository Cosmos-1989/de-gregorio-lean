module
public import DeGregorio.FiniteBand

/-!
# Removing the smoothing on both signs

Take the smoothing scale to zero while keeping the two separations
fixed. Joint continuity of the regularized conservative rates suffices
for all three compact integrations.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Flux

structure Transport (v u : Field) (s t : ℝ) : Prop where
  scalar : Smooth v
  vel : Smooth u
  per : Periodic v
  uper : Periodic u
  equation : ∀ τ ∈ uIcc s t, ∀ x, material u v τ x = dx u τ x * v τ x

def softNet (v u : Field) (d τ a b : ℝ) :=
  net (softField v d τ) (softField (-v) d τ) (softAdv v u d τ)
    (softAdv (-v) u d τ) (u τ) a b

theorem soft_joint {X : Type*} [TopologicalSpace X] {v : Field} (hv : Smooth v)
    {d t : X → ℝ} (hd : Continuous d) (ht : Continuous t) :
    Joint (fun z => softField v (d z) (t z)) :=
  continuous_soft.comp ((hd.comp continuous_fst).prodMk ((sm_joint hv).shift ht))

theorem softAdv_joint {X : Type*} [TopologicalSpace X] {v u : Field} (hv : Smooth v)
    (hu : Smooth u) {d t : X → ℝ} (hd : Continuous d) (ht : Continuous t) :
    Joint (fun z => softAdv v u (d z) (t z)) :=
  Continuous.mul ((sm_joint hu.space_smooth).shift ht)
    ((Continuous.const_mul (soft_joint hv hd ht) 2).sub
      (continuous_loss.comp ((hd.comp continuous_fst).prodMk ((sm_joint hv).shift ht))))

namespace Transport
variable {v u : Field} {s t : ℝ} (h : Transport v u s t)
include h

theorem negative : Transport (-v) u s t := by
  refine ⟨ContDiff.neg h.scalar,h.vel,fun τ x => congrArg Neg.neg (h.per τ x),
    h.uper,fun τ hτ x => ?_⟩
  have hd : dt (-v) τ x = -dt v τ x := (h.scalar.time_deriv τ x).neg.deriv
  have hx : dx (-v) τ x = -dx v τ x := (h.scalar.space_deriv τ x).neg.deriv
  rw [material, hd, hx, Pi.neg_apply, Pi.neg_apply]
  have he := h.equation τ hτ x
  unfold material at he
  linarith only [he]

theorem soft_change {d a b : ℝ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b) :
    band (softField v d t) (softField (-v) d t) a b -
    band (softField v d s) (softField (-v) d s) a b =
    ∫ τ in s..t, softNet v u d τ a b := by
  have hn := h.negative
  have hp : Densities (softField v d) (softField (-v) d) u :=
    ⟨soft_smooth h.scalar hd, soft_smooth hn.scalar hd, h.vel, soft_periodic h.per _,
      soft_periodic hn.per _,h.uper⟩
  rw [hp.band_change s t ha hab]
  apply intervalIntegral.integral_congr
  intro τ hτ
  dsimp only
  rw [adv_soft h.scalar hd (h.equation τ hτ), adv_soft hn.scalar hd (hn.equation τ hτ)]
  rfl

theorem continuous_net {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun z : ℝ × ℝ => softNet v u z.1 z.2 a b) :=
  net_cont (soft_joint h.scalar continuous_fst continuous_snd)
    (soft_joint h.negative.scalar continuous_fst continuous_snd)
    (softAdv_joint h.scalar h.vel continuous_fst continuous_snd)
    (softAdv_joint h.negative.scalar h.vel continuous_fst continuous_snd)
    ((sm_joint h.vel).shift continuous_snd) ha hab

theorem change_at_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    band (softField v 0 t) (softField (-v) 0 t) a b -
    band (softField v 0 s) (softField (-v) 0 s) a b =
    ∫ τ in s..t, softNet v u 0 τ a b := by
  have hc (τ : ℝ) : Continuous (fun d => band (softField v d τ) (softField (-v) d τ) a b) :=
    band_cont (soft_joint h.scalar continuous_id continuous_const)
      (soft_joint h.negative.scalar continuous_id continuous_const) ha hab
  have hi : Continuous (fun d => ∫ τ in s..t, softNet v u d τ a b) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun d τ => softNet v u d τ a b) (h.continuous_net ha hab) s t
  have he := ((hc t).sub (hc s)).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have hg := hi.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  exact tendsto_nhds_unique (he.congr' (eventually_mem_nhdsWithin.mono
    (fun d hd => h.soft_change hd ha hab))) hg

end Transport
end DeGregorio.Flux

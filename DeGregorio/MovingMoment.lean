module
public import DeGregorio.OrientedMoment
public import DeGregorio.MomentTime
public import DeGregorio.FlowArcs

/-!
# The signed moment in a moving frame

The relative velocity vanishes at the moving origin. The derivative
of the transported profile vanishes there to second order, so the
renormalization has no time derivative.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace DeGregorio.Moment

def moving (ε : ℝ) (w X : Field) (a : ℝ) : Field :=
  fun t => oriented ε (w t) (X t a)

variable {w u X : Field} {a t ε : ℝ}

theorem moving_smooth (hw : Smooth w) (hx : Smooth X) (ε a : ℝ) :
    Smooth (moving ε w X a) := by
  have hj : ContDiff ℝ ∞ (fun p : ℝ × ℝ => X p.1 a + ε*p.2) :=
    ((hx.time a).comp contDiff_fst).add (contDiff_const.mul contDiff_snd)
  exact contDiff_const.mul (hw.comp (contDiff_fst.prodMk hj))

theorem moving_periodic (hw : Periodic w) (h : direction ε) (X : Field) (a : ℝ) :
    Periodic (moving ε w X a) :=
  fun t r => congrArg (ε * ·) (turn_periodic h (hw t) (X t a) r)

theorem moving_dt (H : FlowAt w u X t) (h : direction ε) (a : ℝ) :
    dt (moving ε w X a) t =
      transport (oriented ε (w t) (X t a)) (relative ε (u t) (X t a)) := by
  funext r
  let V : Field := fun s _ => u s (X s a)
  have hp := (H.hw.particle (u := V) (X := fun s => X s a + ε*r)
    ((H.ode_at a).add_const (ε*r))).const_mul ε
  have hw : SmoothDatum (w t) := ⟨H.hw.space t,H.pw t⟩
  have hu : SmoothDatum (u t) := ⟨H.hu.space t,H.pu t⟩
  change deriv (fun s => ε * w s (X s a + ε*r)) t = _
  rw [hp.deriv,transport,oriented_deriv h hw,relative_deriv h hu,oriented,relative]
  have he := H.equation (X t a + ε*r)
  simp only [material,dx,V] at he ⊢
  linear_combination ε * he

theorem moving_deriv (H : FlowAt w u X t) (h : direction ε) (ha : w t (X t a) = 0) :
    HasDerivAt (fun s => finite (moving ε w X a s))
      (deriv (w t) (X t a) * deriv (u t) (X t a) +
        2 * ∫ r in Ioi (0:ℝ), work (oriented ε (w t) (X t a)) (relative ε (u t) (X t a)) r) t := by
  have hw : SmoothDatum (w t) := ⟨H.hw.space t,H.pw t⟩
  have hu : SmoothDatum (u t) := ⟨H.hu.space t,H.pu t⟩
  have hi := finite_deriv (moving_smooth H.hw H.smooth ε a) (moving_periodic H.pw h X a) t
  rw [moving_dt H h,finite_transport (oriented_data h hw _) (relative_data h hu _)
    (oriented_zero ha) (relative_zero _ _),oriented_deriv h hw,relative_deriv h hu,
    mul_zero,add_zero] at hi
  exact hi

end DeGregorio.Moment

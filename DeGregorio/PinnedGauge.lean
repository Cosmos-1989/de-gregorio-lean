module
public import DeGregorio.GaugeAgreement
public import DeGregorio.GlobalMotion

/-! # Pinning the velocity at one point

A prescribed point stays at rest exactly when its translated position
follows a characteristic of the mean-zero solution. This determines the
translation on the entire open interval of the competing solution. -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio.Gauge
open Characteristics

variable {u v w r X : Field} {J : Set ℝ} {f : ℝ → ℝ} {T : ℝ}

theorem average_on (e : OnStrip J v r) (ho : IsOpen J) :
    ContDiffOn ℝ ∞ (average r) J := by
  have hi : ContDiffOn ℝ ∞ (fun t => ∫ x in (0:ℝ)..2*π, r t x) J :=
    ContDiffOn.parametric_intervalIntegral ho (f:=r)
      (e.hu.mono (prod_mono (Subset.refl J) (subset_univ _)))
  exact contDiffOn_const.mul hi

theorem drift_on (e : OnStrip J v r) (ho : IsOpen J) (hj : OrdConnected J) (hz : 0 ∈ J)
    (ht : T ∈ J) : HasDerivAt (drift r) (average r T) T := by
  have hc := (average_on e ho).continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (hj.uIcc_subset hz ht)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter ho T ht) (hc.continuousAt (ho.mem_nhds ht))

def frame (X : Field) (a t : ℝ) := X t a - a

theorem smooth_frame (hx : Smooth X) (a : ℝ) : ContDiff ℝ ∞ (frame X a) :=
  (hx.time a).sub contDiff_const

theorem frame_deriv (m : Motion u X) (a t : ℝ) :
    deriv (frame X a) t = u t (X t a) := ((m.equation t a).sub_const a).deriv

theorem rest (m : Motion u X) (a t : ℝ) : speed (frame X a) u t a = 0 := by
  rw [speed,frame_deriv m,frame,add_sub_cancel,sub_self]

theorem pinned_path (h : Solution f w u) (m : Motion u X) (e : OnStrip J v r)
    (h₀ : v 0 = f) (ho : IsOpen J) (hj : OrdConnected J) (hz : 0 ∈ J)
    {a : ℝ} (ha : ∀ t ∈ J, r t a = 0) (ht : T ∈ J) : a - drift r T = X T a := by
  have hd (t : ℝ) (hs : t ∈ J) :
      HasDerivAt (fun s => a - drift r s) (u t (a - drift r t)) t := by
    have he := (agree h e h₀ ho hj hz hs a).2
    rw [ha t hs] at he
    rw [show u t (a - drift r t) = -average r t by linarith only [he]]
    exact (drift_on e ho hj hz hs).const_sub a
  obtain ⟨l,b,hl,hb,hi⟩ := segment_window ho hj hz ht
  have hwin : uIcc 0 T ⊆ Ioo l b := Icc_subset_Ioo hl hb
  obtain ⟨K,hK⟩ := compact_lip h.velocity h.u_periodic (|l|+|b|)
  have hbound : Ioo l b ⊆ Icc (-(|l|+|b|)) (|l|+|b|) := by
    intro t h'
    constructor <;> linarith only [h'.1,h'.2,neg_abs_le l,le_abs_self b,abs_nonneg l,abs_nonneg b]
  exact ODE_solution_unique_of_mem_Ioo (v:=u) (s:=fun _ => univ)
    (f:=fun t => a - drift r t) (g:=fun t => X t a)
    (fun t hs => (hK t (hbound hs)).lipschitzOnWith) (hwin left_mem_uIcc)
    (fun t hs => ⟨hd t (hi (Ioo_subset_Icc_self hs)),mem_univ _⟩)
    (fun t _ => ⟨m.equation t a,mem_univ _⟩)
    (by simp [drift_zero,m.initial]) (hwin right_mem_uIcc)

theorem pinned_agree (h : Solution f w u) (m : Motion u X) (e : OnStrip J v r)
    (h₀ : v 0 = f) (ho : IsOpen J) (hj : OrdConnected J) (hz : 0 ∈ J)
    {a : ℝ} (ha : ∀ t ∈ J, r t a = 0) (ht : T ∈ J) :
    v T = move (frame X a) w T ∧ r T = speed (frame X a) u T := by
  have hp := pinned_path h m e h₀ ho hj hz ha ht
  have he := (agree h e h₀ ho hj hz ht a).2
  rw [ha _ ht,hp] at he
  have hf : frame X a T = -drift r T := by rw [frame,← hp]; ring
  constructor <;> funext x
  · rw [move,hf,← sub_eq_add_neg]
    exact (agree h e h₀ ho hj hz ht x).1
  rw [speed,frame_deriv m,hf,← sub_eq_add_neg,(agree h e h₀ ho hj hz ht x).2]
  linarith only [he]

end DeGregorio.Gauge

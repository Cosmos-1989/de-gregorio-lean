module
public import DeGregorio.CompactDynamics

/-! # Joint continuity under a smooth change of time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics

open scoped ContDiff NNReal

variable {u : Field}

def rescaled (u : Field) (c : ℝ → ℝ) : Field := fun t x => deriv c t * u (c t) x

theorem smooth_rescaled (hu : Smooth u) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    Smooth (rescaled u c) :=
  ((contDiff_infty_iff_deriv.mp hc).2.comp contDiff_fst).mul
    (ContDiff.comp (f:=fun p : ℝ × ℝ => (c p.1,p.2)) hu
      ((hc.comp contDiff_fst).prodMk contDiff_snd))

theorem paths (hu : Smooth u) (pu : Periodic u) {S : ℝ} (hs : 0 < S)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (h₀ : c 0 = 0)
    (hc' : ∀ t, c t ∈ Ioo (-S) S) : ∃ X, Motion (rescaled u c) X := by
  choose F hF d using local_paths hu pu hs
  have self (x : ℝ) : x ∈ Metric.closedBall x 1 := Metric.mem_closedBall_self zero_le_one
  let X : Field := fun t x => F x (x,c t)
  have agrees (x y : ℝ) (hy : y ∈ Metric.closedBall x 1) (t : ℝ) : X t y = F x (y,c t) :=
    unique hu pu hs (d y y (self y)).2 (d x y hy).2
      ((d y y (self y)).1.trans (d x y hy).1.symm) (hc' t)
  refine ⟨X,?_,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t,x⟩
    have hfx := (hF x).continuousAt (x:=(x,c t)) (prod_mem_nhds
      (Metric.closedBall_mem_nhds x one_pos)
      (Icc_mem_nhds (hc' t).1 (hc' t).2))
    have hh : Continuous (fun p : ℝ × ℝ => (p.2,c p.1)) :=
      continuous_snd.prodMk (hc.continuous.comp continuous_fst)
    have e : ContinuousAt (F x ∘ fun p : ℝ × ℝ => (p.2,c p.1)) (t,x) :=
      ContinuousAt.comp (f:=fun p : ℝ × ℝ => (p.2,c p.1)) hfx hh.continuousAt
    apply e.congr_of_eventuallyEq
    have he : Tendsto Prod.snd (𝓝 ((t,x):ℝ × ℝ)) (𝓝 x) := continuous_snd.continuousAt
    exact (he.eventually (Metric.closedBall_mem_nhds x one_pos)).mono
      (fun p hp => agrees x p.2 hp p.1)
  · intro x
    unfold X
    rw [h₀]
    exact (d x x (self x)).1
  · intro t x
    rw [rescaled,mul_comm]
    exact ((d x x (self x)).2 (c t) (hc' t)).comp t
      (((contDiff_infty_iff_deriv.mp hc).1 t).hasDerivAt)

theorem local_motion (hu : Smooth u) (pu : Periodic u) {T : ℝ} (ht : 0 ≤ T) :
    ∃ v X : Field, Smooth v ∧ Motion v X ∧ ∀ t ∈ Icc 0 T, v =ᶠ[𝓝 t] u := by
  obtain ⟨c,hc,hs,hi⟩ := Galerkin.clamp (r:=T+1) (s:=T+2) (by linarith) (by linarith)
  have h₀ : c 0 = 0 := (hi 0 (by constructor <;> linarith)).eq_of_nhds
  obtain ⟨X,hX⟩ := paths hu pu (by linarith : 0 < T+2) hc h₀ hs
  refine ⟨rescaled u c,X,smooth_rescaled hu hc,hX,?_⟩
  intro t ht
  have he := hi t (by constructor <;> linarith [ht.1,ht.2])
  filter_upwards [he,he.deriv] with s es ed
  change c s = s at es
  funext x
  rw [rescaled,es,ed,deriv_id,one_mul]

end DeGregorio.Characteristics

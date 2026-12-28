module
public import DeGregorio.SmoothMotion
public import DeGregorio.EndpointContinuation
public import DeGregorio.Before

/-! # Compatible characteristics for the maximal smooth solution -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Patch
open Characteristics

variable {f : ℝ → ℝ} {w u : Field} {T : ℝ}

theorem flow (p : Patch f) {t : ℝ} (hp : p.covers t) (ht : 0 ≤ t) :
    ∃ Y, RegularFlow p.w p.u Y t := by
  have h := p.valid t hp
  obtain ⟨Y,hy,h₀,he⟩ := smooth_flow h.hu h.pu ht
  exact ⟨Y,ht,fun s hs =>
    ⟨p.valid s ⟨p.around.1.trans_le hs.1,hs.2.trans_lt hp.2⟩,hy,h₀,he s hs⟩⟩

theorem compatible {w' u' X X' : Field} (h : RegularFlow w u X T)
    (h' : RegularFlow w' u' X' T) (eq : ∀ t ∈ Icc 0 T, u t = u' t) : X T = X' T := by
  funext a
  apply trajectory_unique (x:=fun t => X t a) (y:=fun t => X' t a)
    h.time h.final.hu h.final.pu ((h.first.initial a).trans (h'.first.initial a).symm)
  · intro t ht
    rw [← (h.holds t ht).ode.self_of_nhds a]
    exact h.final.smooth.time_deriv t a
  · intro t ht
    rw [eq t ht,← (h'.holds t ht).ode.self_of_nhds a]
    exact h'.final.smooth.time_deriv t a

theorem Forward.before (h : Forward f w u T) (hT : 0 < T) : ∃ X, Before w u X T := by
  have he (t : ℝ) : ∃ W U Y : Field, t ∈ Ico 0 T →
      RegularFlow W U Y t ∧ ∀ s ∈ Icc 0 t, W s = w s ∧ U s = u s := by
    by_cases ht : t ∈ Ico 0 T
    · obtain ⟨p,hp,eq⟩ := h t ht
      obtain ⟨Y,hy⟩ := p.flow hp ht.1
      exact ⟨p.w,p.u,Y,fun _ => ⟨hy,eq⟩⟩
    · exact ⟨w,u,u,fun hs => (ht hs).elim⟩
  choose W U Y e using he
  refine ⟨fun t => Y t t,hT,?_⟩
  intro t ht
  obtain ⟨a,b⟩ := e t ht
  refine ⟨W t,U t,Y t,a,fun s hs => (b s hs).1,fun s hs => (b s hs).2,?_⟩
  intro s hs
  obtain ⟨c,d⟩ := e s ⟨hs.1,hs.2.trans_lt ht.2⟩
  exact compatible (a.shrink hs) c (fun r hr =>
    (b r (Icc_subset_Icc_right hs.2 hr)).2.trans (d r hr).2.symm)

theorem Forward.recenter (h : Forward f w u T) {a : ℝ} (ha : 0 ≤ a) :
    Forward (w a) (translate a w) (translate a u) (T-a) := by
  intro t ht
  obtain ⟨p,hp,e⟩ := h (a+t) ⟨add_nonneg ha ht.1,by linarith [ht.2]⟩
  have he := (e a ⟨ha,by linarith [ht.1]⟩).1
  have hx : p.covers a := ⟨p.around.1.trans_le ha,by linarith [ht.1,hp.2]⟩
  rw [← he]
  refine ⟨p.recenter hx,(p.recenter_mem hx t).mpr hp,?_⟩
  intro s hs
  exact e (a+s) ⟨add_nonneg ha hs.1,by linarith [hs.2]⟩

end DeGregorio.Patch

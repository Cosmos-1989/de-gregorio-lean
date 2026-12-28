module
public import DeGregorio.InverseMotion
public import DeGregorio.PeriodicLabels
public import DeGregorio.CompatibleFlow

/-! # The transported solution with an independent initial profile -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics
open Material

open scoped ContDiff

def carried (Y : Field) (f : ℝ → ℝ) : Field :=
  fun t x => f (back Y t x) * dx Y t (back Y t x)

variable {u Y : Field} {f : ℝ → ℝ}
namespace Motion
variable (h : Motion u Y) (hu : Smooth u)
include h hu

theorem carry (f : ℝ → ℝ) (t x : ℝ) :
    carried Y f t (Y t x) = f x * dx Y t x := by
  rw [carried,h.left hu]

theorem smooth_carried (pu : Periodic u) (hf : SmoothDatum f) :
    Smooth (carried Y f) :=
  (hf.1.comp (h.inverse hu pu)).mul
    ((show ContDiff ℝ ∞ (Function.uncurry (dx Y)) from (h.smooth hu).space_smooth).comp (contDiff_fst.prodMk (h.inverse hu pu)))

theorem periodic_carried (pu : Periodic u) (hf : SmoothDatum f) :
    Periodic (carried Y f) := by
  intro t y
  obtain ⟨x,rfl⟩ := h.onto hu pu t y
  have hd := (h.smooth hu).space_deriv t
  have he := (hd (x+2*π)).comp x ((hasDerivAt_id' x).add_const (2*π))
  have hh : dx Y t (x+2*π) = dx Y t x := by
    have hv : (Y t) ∘ (fun z => z + 2*π) = (fun z => Y t z + 2*π) :=
      funext (h.lift hu pu t)
    exact (mul_one _).symm.trans (he.unique ((hd x).add_const (2*π) |>.congr_of_eventuallyEq
      (Eventually.of_forall (fun y => congrFun hv y))))
  rw [← h.lift hu pu,h.carry hu,h.carry hu,hf.2,hh]

end Motion

theorem periodic_motion (hu : Smooth u) (pu : Periodic u) {T : ℝ} (ht : 0 ≤ T) :
    ∃ v Y : Field, Smooth v ∧ Periodic v ∧ Motion v Y ∧ ∀ t ∈ Icc 0 T, v =ᶠ[𝓝 t] u := by
  obtain ⟨c,hc,hs,hi⟩ := Galerkin.clamp (r:=T+1) (s:=T+2) (by linarith) (by linarith)
  have h₀ : c 0 = 0 := (hi 0 (by constructor <;> linarith)).eq_of_nhds
  obtain ⟨X,hX⟩ := paths hu pu (by linarith : 0 < T+2) hc h₀ hs
  refine ⟨rescaled u c,X,smooth_rescaled hu hc,
    fun t x => congrArg (deriv c t * ·) (pu (c t) x),hX,?_⟩
  intro t ht
  have he := hi t (by constructor <;> linarith [ht.1,ht.2])
  filter_upwards [he,he.deriv] with s es ed
  change c s = s at es
  funext x
  rw [rescaled,es,ed,deriv_id,one_mul]

/-- The identity holds at the endpoints as a two-sided derivative,
since the material formula extends smoothly past the interval. -/
theorem extension {w X : Field} {T : ℝ} (h : RegularFlow w u X T) (hf : SmoothDatum f) :
    ∃ v : Field, Flux.Transport v u 0 T ∧
      ∀ t ∈ Icc 0 T, Carried X t f (v t) := by
  obtain ⟨V,Y,hV,pV,m,hm⟩ := periodic_motion h.final.hu h.final.pu h.time
  have hr : RegularFlow w u Y T := by
    refine ⟨h.time,fun t ht => ⟨(h.holds t ht).toEvolvesAt,m.smooth hV,m.initial,?_⟩⟩
    filter_upwards [hm t ht] with s hs
    intro x
    rw [← hs]
    exact (m.equation s x).deriv
  have hc := m.smooth_carried hV pV hf
  have hp := m.periodic_carried hV pV hf
  refine ⟨carried Y f,⟨hc,h.final.hu,hp,h.final.pu,?_⟩,?_⟩
  · rw [uIcc_of_le h.time]
    intro t ht x
    obtain ⟨a,rfl⟩ := (hr.shrink ht).onto x
    have he := hr.holds t ht
    have hd := hc.particle (he.ode_at a)
    have hj := ((he.jacobian a).self_of_nhds).const_mul (f a)
    have heq : material u (carried Y f) t (Y t a) =
        f a * (dx u t (Y t a) * dx Y t a) :=
      hd.unique (hj.congr_of_eventuallyEq (Eventually.of_forall fun s => m.carry hV f s a))
    rw [heq,m.carry hV]
    ring
  intro t ht
  have he := Patch.compatible (h.shrink ht) (hr.shrink ht) (fun _ _ => rfl)
  exact ⟨hf,⟨hc.space t,hp t⟩,fun a => by rw [dx,he]; exact m.carry hV f t a⟩

end DeGregorio.Characteristics

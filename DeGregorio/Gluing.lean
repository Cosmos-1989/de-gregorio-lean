module
public import DeGregorio.LocalSolution

/-!
# Reducing the theorem to finite forward horizons

For each target time choose one regular patch containing it. Uniqueness
on the segment to zero ensures that near each time the pointwise choice
is exactly a single smooth solution. No regularity of the choice of the
patch as a function of time is used.
-/

@[expose] public section
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace DeGregorio

theorem smooth_local {f : Field}
    (h : ∀ t, ∃ g : Field, Smooth g ∧ f =ᶠ[𝓝 t] g) : Smooth f := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  obtain ⟨g,hg,he⟩ := h t
  apply (ContDiff.contDiffAt (x := (t,x)) hg).congr_of_eventuallyEq
  have ht : Tendsto Prod.fst (𝓝 ((t,x) : ℝ × ℝ)) (𝓝 t) := continuous_fst.continuousAt
  exact (ht.eventually he).mono (fun z hz => congrFun hz z.2)

theorem glue {w₀ : ℝ → ℝ} (h : ∀ t : ℝ, ∃ p : Patch w₀, p.covers t) :
    ∃ w u : Field, Solution w₀ w u := by
  choose p hp using h
  let w := fun t => (p t).w t
  let u := fun t => (p t).u t
  have hl (t : ℝ) : ∀ᶠ s in 𝓝 t, w s = (p t).w s ∧ u s = (p t).u s := by
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (p t).left (p t).right from hp t)]
      with s hs
    exact (p s).agree (p t) (hp s) hs
  have hs t := (p t).valid t (hp t)
  have hw : Smooth w :=
    smooth_local (fun t => ⟨(p t).w, (hs t).hw, (hl t).mono fun _ h' => h'.1⟩)
  have hu : Smooth u :=
    smooth_local (fun t => ⟨(p t).u, (hs t).hu, (hl t).mono fun _ h' => h'.2⟩)
  refine ⟨w,u,hw,hu,fun t => (hs t).pw t,fun t => (hs t).pu t,(p 0).initial,
    fun t => (p t).normalized t (hp t),fun t => (hs t).hilbert,?_⟩
  intro t x
  have he : dt w t x = dt (p t).w t x :=
    (((hs t).hw.time_deriv t x).congr_of_eventuallyEq
      (show (fun s => w s x) =ᶠ[𝓝 t] fun s => (p t).w s x from
        (hl t).mono fun s hh => congrFun hh.1 x)).deriv
  rw [material, he]
  exact (hs t).equation x

/-- For each nonnegative finite horizon
there is a smooth solution defined on some open interval containing [0,T].
At T = 0 this also asks for local existence. -/
def FiniteForwardExistence : Prop :=
  ∀ w₀ : ℝ → ℝ, SmoothDatum w₀ → ∀ T : ℝ, 0 ≤ T → ∃ p : Patch w₀, p.covers T

theorem regularity_iff_finite_forward : GlobalRegularity ↔ FiniteForwardExistence := by
  rw [regularity_iff_existence]
  constructor
  · intro h w₀ hw T ht
    obtain ⟨w,u,hs⟩ := h w₀ hw
    let p : Patch w₀ := ⟨w,u,-1,T+1,⟨by norm_num,by linarith⟩,hs.initial,
      fun t _ => hs.evolvesAt t, fun t _ => hs.normalized t⟩
    exact ⟨p, show -1 < T ∧ T < T + 1 from ⟨by linarith,by linarith⟩⟩
  · intro h w₀ hw
    apply glue
    intro t
    rcases le_total 0 t with ht|ht
    · exact h w₀ hw t ht
    · have hneg : SmoothDatum (fun x => -w₀ x) :=
        ⟨hw.1.neg, fun y => congrArg Neg.neg (hw.2 y)⟩
      obtain ⟨p,hp⟩ := h _ hneg (-t) (neg_nonneg.mpr ht)
      exact ⟨p.backwards, p.backwards_covers hp⟩

end DeGregorio

module
public import DeGregorio.Main
public import DeGregorio.PinnedGauge

/-! # Smooth extension in two velocity gauges and comparison without a gauge -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio
open Gauge
open Characteristics (global_motion)

/-- Smoothness of the competing pair is required only on its open time
interval. Both mean-zero and point-normalized solutions extend uniquely.
Without a normalization the theorem gives the precise translation. -/
theorem global_extension (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (pf : Function.Periodic f (2*π)) :
    let solves := fun (J : Set ℝ) (v r : ℝ → ℝ → ℝ) =>
      ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (Function.uncurry r) (J ×ˢ univ) ∧
      (∀ t ∈ J, Function.Periodic (v t) (2*π)) ∧ (∀ t ∈ J, Function.Periodic (r t) (2*π)) ∧
      v 0 = f ∧
      (∀ t ∈ J, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (r t) x : ℝ) : ℂ)) n =
        (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (v t x : ℂ)) n) ∧
      ∀ t ∈ J, ∀ x, deriv (fun s => v s x) t + r t x*deriv (v t) x = deriv (r t) x*v t x
    let M := fun (r : ℝ → ℝ → ℝ) (t : ℝ) => (2*π)⁻¹ * ∫ x in (0:ℝ)..2*π, r t x
    ∃ w u, solves univ w u ∧ (∀ t, M u t = 0) ∧
      (∀ J : Set ℝ, IsOpen J → OrdConnected J → 0 ∈ J → ∀ v r, solves J v r →
        (∀ t ∈ J, IntervalIntegrable (M r) volume 0 t ∧
          ∀ x, v t x = w t (x - ∫ s in (0:ℝ)..t, M r s) ∧
            r t x = u t (x - ∫ s in (0:ℝ)..t, M r s) + M r t) ∧
        ((∀ t ∈ J, M r t = 0) → EqOn v w J ∧ EqOn r u J)) ∧
      ∀ a : ℝ, ∃ W U, solves univ W U ∧ (∀ t, U t a = 0) ∧
        ∀ J : Set ℝ, IsOpen J → OrdConnected J → 0 ∈ J → ∀ v r, solves J v r →
          (∀ t ∈ J, r t a = 0) → EqOn v W J ∧ EqOn r U J := by
  intro solves M
  obtain ⟨w,u,h,_,_⟩ := periodic_de_gregorio f ⟨hf,pf⟩
  have localize {J v r} (e : solves J v r) : OnStrip J v r :=
    ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.2.1,e.2.2.2.2.2.2⟩
  have bundle {v r : Field} (he : ∀ t, EvolvesAt v r t) (hi : v 0 = f) :
      solves univ v r := by
    refine ⟨(ContDiff.contDiffOn (he 0).hw).mono (subset_univ _),
      (ContDiff.contDiffOn (he 0).hu).mono (subset_univ _),fun t _ => (he t).pw t,
      fun t _ => (he t).pu t,hi,fun t _ => (he t).hilbert,fun t _ => (he t).equation⟩
  refine ⟨w,u,bundle h.evolvesAt h.initial,fun t => by simp [M,h.normalized],?_,?_⟩
  · intro J ho hj hz v r e
    have H := localize e
    have hc := (average_on H ho).continuousOn
    have ha {t : ℝ} (ht : t ∈ J) := agree h H e.2.2.2.2.1 ho hj hz ht
    refine ⟨fun t ht => ⟨(hc.mono (hj.uIcc_subset hz ht)).intervalIntegrable,ha ht⟩,?_⟩
    intro hm
    have eqs {t : ℝ} (ht : t ∈ J) (x : ℝ) : v t x = w t x ∧ r t x = u t x := by
      have hd : drift r t = 0 :=
        (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))
          (fun s hs => hm s (hj.uIcc_subset hz ht hs))).trans (by simp)
      have hM : average r t = 0 := hm _ ht
      simpa only [hd,hM,sub_zero,add_zero] using ha ht x
    exact ⟨fun _ ht => funext fun x => (eqs ht x).1,fun _ ht => funext fun x => (eqs ht x).2⟩
  · intro a
    obtain ⟨X,m⟩ := global_motion h.velocity h.u_periodic
    have hc := smooth_frame (m.smooth h.velocity) a
    have hi : move (frame X a) w 0 = f := by
      funext x
      simp only [move,frame,m.initial,sub_self,add_zero,h.initial]
    refine ⟨_,_,bundle (fun t => transport (h.evolvesAt t) hc) hi,rest m a,?_⟩
    intro J ho hj hz v r e ha
    have he {t : ℝ} (ht : t ∈ J) := pinned_agree h m (localize e) e.2.2.2.2.1 ho hj hz ha ht
    exact ⟨fun _ ht => (he ht).1,fun _ ht => (he ht).2⟩

end DeGregorio

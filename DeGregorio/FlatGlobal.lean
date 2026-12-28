module
public import DeGregorio.CriticalGrowth
public import DeGregorio.FlatTransport

/-! # Global solutions when every zero is flat -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flat

def GlobalFor (f : ℝ → ℝ) : Prop :=
  ∃ w u : Field, Solution f w u ∧
    (∀ w' u' : Field, Solution f w' u' → w' = w ∧ u' = u) ∧
    ∀ T : ℝ, 0 < T → StripBound w u T

def NoTerminal (f : ℝ → ℝ) := ∀ w u T, ¬Patch.Terminal f w u T

theorem global_of_no_terminal {f : ℝ → ℝ} (hf : SmoothDatum f)
    (hp : NoTerminal f) (hn : NoTerminal (fun x => -f x)) : GlobalFor f := by
  have reach {g : ℝ → ℝ} (hg : SmoothDatum g) (h : NoTerminal g) (t : ℝ) (ht : 0 ≤ t) :
      ∃ p : Patch g, p.covers t := by
    by_contra! e
    obtain ⟨w,u,T,he⟩ := Patch.terminal_of_missed hg ht e
    exact h w u T he
  have neg : SmoothDatum (fun x => -f x) := ⟨hf.1.neg,fun t => congrArg Neg.neg (hf.2 t)⟩
  have both (t : ℝ) : ∃ p : Patch f, p.covers t := by
    rcases le_total 0 t with ht|ht
    · exact reach hf hp t ht
    obtain ⟨p,h⟩ := reach neg hn (-t) (neg_nonneg.mpr ht)
    exact ⟨p.backwards,p.backwards_covers h⟩
  obtain ⟨w,u,h⟩ := glue both
  exact ⟨w,u,h,fun _ _ h' => h'.unique h,fun T _ => strip_bound h.vorticity h.velocity T⟩

theorem Patch.Terminal.nonflat {f : ℝ → ℝ} {w u : Field} {T : ℝ}
    (h : Patch.Terminal f w u T) : ∃ x, f x = 0 ∧ ¬Vanishes f x := by
  obtain ⟨a,ha,_,e⟩ := h.last
  obtain ⟨z,hz⟩ := e.has_exceptional
  have he := e.toBefore.exceptional_zero e.short hz
  have hn := e.toBefore.exceptional_nonflat e.short hz
  rw [Patch.translate,add_zero] at he hn
  obtain ⟨W,U,Y,r,hr,hr'⟩ := h.initial_flow ha
  obtain ⟨x,rfl⟩ := r.onto z
  rw [← hr'] at he hn
  rw [← hr]
  exact ⟨x,(r.zero_iff x).mp he,fun hv => hn (advected r x hv)⟩

theorem flat_global {f : ℝ → ℝ} (hf : SmoothDatum f)
    (h : ∀ x, f x = 0 → Vanishes f x) : GlobalFor f := by
  refine global_of_no_terminal hf ?_ ?_
  · intro w u T ht
    obtain ⟨x,hx,hn⟩ := ht.nonflat
    exact hn (h x hx)
  · intro w u T ht
    obtain ⟨x,hx,hn⟩ := ht.nonflat
    exact hn ((h x (neg_eq_zero.mp hx)).negative hf.1)

end DeGregorio

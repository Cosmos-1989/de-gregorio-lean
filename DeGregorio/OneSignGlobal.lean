module
public import DeGregorio.QuietSaving
public import DeGregorio.FlatGlobal

/-! # Any finite obstruction requires both signs at arbitrarily large amplitude -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Closure Fisher


theorem Critical.pairs {w u X : Field} {T : ℝ} (h : Critical w u X T) (W : ℝ) :
    ∃ s ∈ Ico 0 T, ∃ x y, y ∈ Ioc x (x+π) ∧ w s x < -W ∧ W < w s y := by
  obtain ⟨c,_,K₀,K₁,b⟩ := h.restart
  by_contra! hn
  apply no_information b h
  refine quiet_controls b (le_max_left 1 W) (fun s hs x _ y hy hx => ?_)
  exact (hn s hs x y hy (hx.trans_le (neg_le_neg (le_max_right ..)))).trans (le_max_right ..)

def Unipolar (f : ℝ → ℝ) : Prop := ∀ x y, 0 ≤ f x * f y

theorem Unipolar.neg {f : ℝ → ℝ} (h : Unipolar f) : Unipolar (fun x => -f x) := by
  intro x y
  simpa only [neg_mul_neg] using h x y

theorem Unipolar.flow {w u X : Field} {T : ℝ} (h : Unipolar (w 0)) (p : RegularFlow w u X T) :
    Unipolar (w T) := by
  intro x y
  obtain ⟨a,rfl⟩ := p.onto x
  obtain ⟨b,rfl⟩ := p.onto y
  rw [p.advect,p.advect,mul_mul_mul_comm]
  exact mul_nonneg (h a b) (mul_pos (p.jac_pos a) (p.jac_pos b)).le

theorem Unipolar.exists_forever {f : ℝ → ℝ} (hf : Unipolar f) : NoTerminal f := by
  intro w u T h
  obtain ⟨a,ha,Y,e⟩ := h.last
  obtain ⟨s,hs,x,y,_,hx,hy⟩ := e.pairs 0
  obtain ⟨W,U,Z,r,h₀,h₁⟩ := h.initial_flow ha
  have h' : Unipolar (Patch.translate a w 0) := by
    rw [Patch.translate,add_zero,← h₁]
    exact Unipolar.flow (h₀.symm ▸ hf) r
  obtain ⟨p⟩ := e.toBefore.segment s hs
  rw [← p.w₀] at h'
  have hp := h'.flow p.regular x y
  rw [p.w_end] at hp
  rw [neg_zero] at hx
  exact (mul_neg_of_neg_of_pos hx hy).not_ge hp

theorem sign_global {f : ℝ → ℝ} (hf : SmoothDatum f) (h : Unipolar f) : GlobalFor f :=
  global_of_no_terminal hf h.exists_forever h.neg.exists_forever

end DeGregorio

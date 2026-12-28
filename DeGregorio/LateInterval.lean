module
public import DeGregorio.CompatibleFlow
public import DeGregorio.Active
public import DeGregorio.FlowArcs

/-! # Every finite obstruction yields a short terminal interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Flat Sobolev Galerkin

/-- A putative terminal solution. The lower bound comes from the local
existence theorem and is the only blow-up assumption in this structure. -/
structure Critical (w u X : Field) (T : ℝ) : Prop extends Before w u X T where
  short : Short w T
  lower : ∀ t ∈ Ico 0 T, t + radius (square (w t)) ≤ T

theorem Before.mean {w u X : Field} {T t : ℝ} (h : Before w u X T)
    (ht : t ∈ Ico 0 T) : Fourier.mean (w t) = Fourier.mean (w 0) := by
  obtain ⟨p⟩ := h.segment _ ht
  rw [← p.w_end,← p.w₀]
  exact p.regular.mean

theorem Patch.Terminal.last {f : ℝ → ℝ} {w u : Field} {T : ℝ} (h : Patch.Terminal f w u T) :
    ∃ a ∈ Ico 0 T, ∃ Y, Critical (Patch.translate a w) (Patch.translate a u) Y (T-a) := by
  obtain ⟨X,hx⟩ := h.solve.before h.time
  let m := Fourier.mean (w 0)
  have hk := zero_lt_one.trans_le (threshold_bound m)
  let δ := min T (min (horizon m) (1/(100*threshold m)))
  have hd : 0 < δ := lt_min h.time (lt_min (horizon_bounds m).1 (by positivity))
  have h₁ : δ ≤ T := min_le_left _ _
  have h₂ : δ ≤ horizon m := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ 1/(100*threshold m) := (min_le_right _ _).trans (min_le_right _ _)
  let a := T-δ
  have ha : a ∈ Ico 0 T := ⟨sub_nonneg.mpr h₁,sub_lt_self T hd⟩
  obtain ⟨Y,hy⟩ := (h.solve.recenter ha.1).before (sub_pos.mpr ha.2)
  refine ⟨a,ha,Y,hy,?_,?_⟩
  · have e : Fourier.mean (Patch.translate a w 0) = m := by
      rw [Patch.translate,add_zero]
      exact hx.mean ha
    rw [Short,K,e,show T-a = δ by unfold a; ring]
    exact ⟨h₂,by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp h₃⟩
  · intro s hs
    have hm : a+s ∈ Ico 0 T := ⟨add_nonneg ha.1 hs.1,by linarith [hs.2]⟩
    have he := h.lower hm (B:=square (w (a+s))) le_rfl
    rw [Patch.translate]
    linarith only [he]

theorem Patch.Terminal.initial_flow {f : ℝ → ℝ} {w u : Field} {T : ℝ}
    (h : Patch.Terminal f w u T) {a : ℝ} (ha : a ∈ Ico 0 T) :
    ∃ W U Y, RegularFlow W U Y a ∧ W 0 = f ∧ W a = w a := by
  obtain ⟨p,hp,e⟩ := h.solve a ha
  obtain ⟨Y,r⟩ := p.flow hp ha.1
  exact ⟨p.w,p.u,Y,r,p.initial,(e a (right_mem_Icc.mpr ha.1)).1⟩

theorem critical_of_failure (h : ¬GlobalRegularity) : ∃ w u X T, Critical w u X T := by
  obtain ⟨_,w,u,T,_,ht⟩ := Patch.terminal_of_failure h
  obtain ⟨a,_,Y,e⟩ := ht.last
  exact ⟨_,_,Y,T-a,e⟩

end DeGregorio

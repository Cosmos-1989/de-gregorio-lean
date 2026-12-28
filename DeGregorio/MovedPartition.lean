module
public import DeGregorio.Division

/-! # Transported signs and the uniform bound on the complementary arcs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Crossing


namespace Cycle
variable {f : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (p : Cycle f E a)

variable {g Y : ℝ → ℝ} (h : Transport f g Y)

include h

theorem marked_zero (hx : x ∈ retained f E) : g (Y x) = 0 :=
  (h.roots _).mpr (endpoint_zero hx.1)

theorem core_zero (hx : x ∈ retained f E) : core g (Y '' E) (Y x) = 0 := by
  apply abs_nonpos_iff.mp
  exact (core_le ..).trans (by rw [marked_zero h hx,abs_zero])

theorem fits : (p.moved h).Fits (core g (Y '' E)) := by
  refine ⟨fun i => ⟨core_zero h (p.leading i).left,core_zero h (p.kept i),
      core_zero h (p.trailing i).right⟩,?_,?_,?_⟩
  · intro i z hz
    obtain ⟨x,rfl⟩ := h.onto z
    by_contra! hp
    obtain ⟨hs,he⟩ := h.core_sign hp.ne'
    rw [sign_of_pos hp,sign_of_neg (p.negative i (h.inside.mp hz) hs)] at he
    norm_num at he
  · intro i z hz
    obtain ⟨x,rfl⟩ := h.onto z
    by_contra! hp
    obtain ⟨hs,he⟩ := h.core_sign hp.ne
    rw [sign_of_neg hp,sign_of_pos (p.positive i (h.inside.mp hz) hs)] at he
    norm_num at he
  intro z hz hn
  obtain ⟨x,rfl⟩ := h.onto z
  obtain ⟨i,hi⟩ := p.assign (h.period.mp hz) (h.core_sign hn).1
  refine ⟨i,h.inside.mpr ?_⟩
  rcases hi with h₁|h₁
  · exact ⟨h₁.1,h₁.2.trans (p.trailing i).lt⟩
  exact ⟨(p.leading i).lt.trans h₁.1,h₁.2⟩

include p h

theorem discarded {W : ℝ} (hw : 0 ≤ W) (ho : ∀ x ∈ omitted f E, |g (Y x)| ≤ W) (z : ℝ) :
    |rest g (Y '' E) z| ≤ W := by
  have hp := h.pattern p.toPattern
  have hf : Function.Periodic (core g (Y '' E)) (2*π) := by
    intro x
    by_cases he : principal g (Y '' E) x
    · rw [core_eq (hp.repeat_principal.mpr he),core_eq he,h.smooth.2]
    rw [core_off (mt hp.repeat_principal.mp he),core_off he]
  have hr : Function.Periodic (rest g (Y '' E)) (2*π) := h.smooth.2.sub hf
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos z (Y a)
  rw [← (hr.zsmul n).sub_eq z]
  obtain ⟨x,hx⟩ := h.onto (z-n • (2*π))
  rw [← hx] at hn ⊢
  by_cases hh : principal f E x
  · rw [rest,core_eq (h.primary.mpr hh),sub_self,abs_zero]
    exact hw
  rw [rest,core_off (mt h.primary.mp hh),sub_zero]
  by_cases hz : f x = 0
  · rw [(h.roots _).mpr hz,abs_zero]; exact hw
  have ha := endpoint_zero p.start.1
  have hl := hn.1.lt_of_ne (fun he => hz (by rwa [← h.inc.injective he]))
  obtain ⟨l,r,_,_,hg,hi⟩ := enclosing_arc p.smooth.1.continuous ha ((p.smooth.2 a).trans ha)
    (h.period.mp ⟨hl,hn.2⟩) hz
  exact ho x ⟨l,r,hg,fun e => hh ⟨l,r,⟨hg,.inl e⟩,hi⟩,fun e => hh ⟨l,r,⟨hg,.inr e⟩,hi⟩,hi⟩

end Cycle
end DeGregorio.Local

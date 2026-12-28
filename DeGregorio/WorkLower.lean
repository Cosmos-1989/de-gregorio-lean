module
public import DeGregorio.SourceSign
public import DeGregorio.PrincipalAction

/-! # A per-ray comparison with two nonnegative source costs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher Material Ray


def Majorized (F : ℝ × ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ H, Integrable H quadrant ∧ (∫ q, H q ∂quadrant) ≤ B ∧
    ∀ r s : ℝ, 0 < r → 0 < s → F (r,s) ≤ H (r,s)

theorem Majorized.add {F H : ℝ × ℝ → ℝ} {B D : ℝ} (hf : Majorized F B) (hh : Majorized H D) :
    Majorized (F+H) (B+D) := by
  obtain ⟨f,hi,hb,hl⟩ := hf
  obtain ⟨g,hj,hd,hu⟩ := hh
  refine ⟨f+g,hi.add hj,?_,fun r s hr hs => add_le_add (hl r s hr hs) (hu r s hr hs)⟩
  rw [integral_add' hi hj]
  exact add_le_add hb hd

namespace Slice

variable {ι : Type*} {d : Division ι} {f u : ℝ → ℝ} {E : Set ℝ} {G : ℝ × ℝ → ℝ}
    {c S K₀ K₁ W R C A V ε : ℝ} (h : Slice d f u E G c S K₀ K₁ W R C A V)
local notation "Y" => level f c K₀ K₁
local notation "g" => core f E
local notation "Z" => allowance Y R A V
include h

theorem core_test : ∃ P, Flux.Test g P := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth h.smooth
  exact ⟨_,(masked_test h.assigned.pattern ht).1⟩

theorem work_lower [Fintype ι] (he : direction ε) (i : ι) {B : ℝ}
    (ha : Majorized (d.charge g ε i (-1)) B) (hb : Majorized (d.charge g ε i 1) B) :
    d.reward g ε i ≤ 2 * (∫ r in Ioi (0:ℝ), d.sourceAction g g ε i r) + 4*B := by
  obtain ⟨H,hi,hb',hh⟩ := ha.add hb
  obtain ⟨hj,hrow⟩ := d.row_int g h.family.admissible he i
  obtain ⟨_,ht⟩ := h.core_test
  have hf := h.sep.fits
  have hv := hf.compact he ht i
  have hz := (hf.1 i).2.1
  have hm := external_comparison (l:=d.length ε i) (turned_test he ht (d.mid i))
    (oriented_zero hz) hv (fun t hu => d.ray_inside hu)
    (fun t h' => d.ray_outside fun hx => hx.2.not_ge h')
    (h.core_action he i).1 (hj.sub hi) (fun r s hr hs =>
      (sub_le_sub le_rfl (hh r s hr hs)).trans (d.charge_bound hf ht.periodic he i hr hs))
  rw [integral_sub' hj hi,hrow] at hm
  unfold Division.reward Division.sourceAction
  linarith only [hb',hm]

end Slice
end DeGregorio.Local

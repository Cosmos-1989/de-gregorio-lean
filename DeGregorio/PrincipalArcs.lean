module
public import DeGregorio.Active
public import Mathlib.Data.Set.Card

/-!
# Principal arcs on the lift

Use pairs of endpoints, allowing both orientations of incidence at
a zero. On the circle it suffices to use arcs having an active endpoint
in one fixed fundamental interval. The bound counts even duplicates
arising when both endpoints can serve as representatives.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio
namespace SignArc

variable {f : ℝ → ℝ} {a b c d p : ℝ}

theorem shift (h : SignArc f a b) (hf : Function.Periodic f p) :
    SignArc f (a-p) (b-p) := by
  refine ⟨sub_lt_sub_right h.length _, (hf.sub_eq _).trans h.left, (hf.sub_eq _).trans h.right, ?_⟩
  intro x hx
  rw [← hf x]
  exact h.interior _ ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem same_left (h : SignArc f a b) (k : SignArc f a d) : b = d := by
  rcases lt_trichotomy b d with he|he|he
  · exact (k.interior b ⟨h.length, he⟩ h.right).elim
  · exact he
  exact (h.interior d ⟨k.length, he⟩ k.right).elim

theorem same_right (h : SignArc f a b) (k : SignArc f c b) : a = c := by
  rcases lt_trichotomy a c with he|he|he
  · exact (h.interior c ⟨he,k.length⟩ k.left).elim
  · exact he
  exact (k.interior a ⟨he,h.length⟩ h.left).elim

theorem ordered (h : SignArc f a b) (k : SignArc f c d) (he : b < d) : b ≤ c :=
  le_of_not_gt fun hg => k.interior b ⟨hg,he⟩ h.right

theorem size (h : SignArc f a b) (hf : Function.Periodic f (2*π)) : b-a ≤ 2*π := by
  by_contra! he
  exact h.interior (a + 2*π) ⟨lt_add_of_pos_right a two_pi_pos, by linarith⟩
    ((hf a).trans h.left)

end SignArc

def incident (f : ℝ → ℝ) (S : Set ℝ) : Set (ℝ × ℝ) :=
  {z | SignArc f z.1 z.2 ∧ (z.1 ∈ S ∨ z.2 ∈ S)}

theorem incidence_bound (f : ℝ → ℝ) {S : Set ℝ} (hs : S.Finite) :
    (incident f S).Finite ∧ (incident f S).ncard ≤ 2 * S.ncard := by
  let A := {z : ℝ × ℝ | SignArc f z.1 z.2 ∧ z.1 ∈ S}
  let B := {z : ℝ × ℝ | SignArc f z.1 z.2 ∧ z.2 ∈ S}
  have ia : InjOn Prod.fst A := by
    rintro ⟨a,b⟩ ⟨ha,_⟩ ⟨c,d⟩ ⟨hb,_⟩ he
    change a = c at he
    subst c
    exact Prod.ext rfl (ha.same_left hb)
  have ib : InjOn Prod.snd B := by
    rintro ⟨a,b⟩ ⟨ha,_⟩ ⟨c,d⟩ ⟨hb,_⟩ he
    change b = d at he
    subst d
    exact Prod.ext (ha.same_right hb) rfl
  have ma : MapsTo Prod.fst A S := fun _ h => h.2
  have mb : MapsTo Prod.snd B S := fun _ h => h.2
  have ee : incident f S = A ∪ B := by
    ext z
    exact and_or_left
  rw [ee,two_mul]
  exact ⟨(hs.of_injOn ma ia).union (hs.of_injOn mb ib), (ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_le_ncard_of_injOn _ ma ia hs) (ncard_le_ncard_of_injOn _ mb ib hs))⟩

theorem representative_arc {f : ℝ → ℝ} (hf : Function.Periodic f (2*π))
    {S : Set ℝ} {a b : ℝ} (ha : (a,b) ∈ incident f (lifts S)) :
    ∃ n : ℤ, (a - n • (2*π), b - n • (2*π)) ∈ incident f S := by
  rcases ha with ⟨h,⟨n,hn⟩|⟨n,hn⟩⟩
  · exact ⟨n, h.shift (hf.zsmul n), Or.inl hn⟩
  · exact ⟨n, h.shift (hf.zsmul n), Or.inr hn⟩

end DeGregorio

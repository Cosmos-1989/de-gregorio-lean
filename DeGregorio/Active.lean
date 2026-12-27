module
public import DeGregorio.Omitted

/-! # Reduction to finitely many expanding zeros on the circle -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio
open Flow Flat

def representatives (w X : Field) (T : ℝ) := Ico 0 (2 * π) ∩ exceptional w X T

def lifts (S : Set ℝ) : Set ℝ := {x | ∃ n : ℤ, x - n • (2 * π) ∈ S}

namespace Before
variable {w u X : Field} {T : ℝ} (h : Before w u X T)
include h

theorem exceptional_shift (n : ℤ) (x : ℝ) :
    x - n • (2 * π) ∈ exceptional w X T ↔ x ∈ exceptional w X T := by
  have hf : ∀ t ∈ Ico 0 T, Function.Periodic (Flow.trace X w t) (n • (2 * π)) :=
    fun t ht => (h.periodic ht).zsmul n
  constructor
  · exact fun he hn => he (local_shift hf hn)
  · intro he hn
    have hm := local_shift (fun t ht => (hf t ht).neg) hn
    rw [sub_neg_eq_add, sub_add_cancel] at hm
    exact he hm

theorem representatives_lift : lifts (representatives w X T) = exceptional w X T := by
  ext x
  constructor
  · rintro ⟨n,_,hn⟩
    exact (h.exceptional_shift n x).mp hn
  · intro hx
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
    rw [zero_add] at hn
    exact ⟨n,hn,(h.exceptional_shift n x).mpr hx⟩

variable (ht : Short w T)
include ht

theorem isolated {x : ℝ} (hx : x ∈ exceptional w X T) : IsolatedZero (w 0) x := by
  have hf := h.w_data (left_mem_Ico.mpr h.pos)
  exact Classical.byContradiction fun hn =>
    h.exceptional_nonflat ht hx (accumulation_flat hf (h.exceptional_zero ht hx) hn)

theorem finite_period : (representatives w X T).Finite := by
  have hf := finite_isolated (f := w 0)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).inter_right (exceptional_closed w X T))
    (fun _ hx => h.isolated ht hx.2)
  exact hf.subset (fun _ hx => ⟨Ico_subset_Icc_self hx.1, hx.2⟩)

theorem omitted_bound :
    ∃ M, ∀ y ∈ omitted (w 0) (exceptional w X T), ∀ t ∈ Ico 0 T, |w t (X t y)| ≤ M := by
  let D := omitted (w 0) (exceptional w X T)
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).inter_right (isClosed_closure (s := D))
  have hb (x : ℝ) (hx : x ∈ Icc 0 (2 * π) ∩ closure D) :
      locallyBounded (Flow.trace X w) T x := by
    by_contra he
    have hz : x ∈ exceptional w X T := he
    exact isolates_omitted hz (h.isolated ht hz) hx.2
  obtain ⟨M,hM⟩ := compact_uniform hc hb
  refine ⟨M, fun x hx t ht' => ?_⟩
  obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos x 0
  rw [zero_add] at hn
  have h₀ := h.w_data (left_mem_Ico.mpr h.pos)
  have hd := omitted_shift (h₀.2.zsmul n) (h.exceptional_shift n) hx
  have he := hM _ ⟨Ico_subset_Icc_self hn,subset_closure hd⟩ t ht'
  have hp := ((h.periodic ht').zsmul n).sub_eq x
  change w t (X t (x - n • (2 * π))) = w t (X t x) at hp
  rwa [Flow.trace, hp] at he

theorem reduction :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ Ico 0 (2 * π) ∧
      (∀ x ∈ lifts S, IsolatedZero (w 0) x ∧ ∀ t ∈ Ico 0 T, 2 * K w < dx u t (X t x)) ∧
      ∃ M, ∀ y ∈ omitted (w 0) (lifts S), ∀ t ∈ Ico 0 T, |w t (X t y)| ≤ M := by
  refine ⟨representatives w X T, h.finite_period ht, inter_subset_left, ?_⟩
  rw [h.representatives_lift]
  exact ⟨fun _ hx => ⟨h.isolated ht hx, fun _ hs => h.exceptional_high ht hx hs⟩, h.omitted_bound ht⟩

end Before
end DeGregorio

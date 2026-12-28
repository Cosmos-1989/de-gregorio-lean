module
public import DeGregorio.InsertAccuracy
public import DeGregorio.MassBudget

/-! # One initial profile for each candidate radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


structure Insertion (w u X : Field) (T z R A K : ℝ) : Prop where
  spread : Spread w u X T z R
  gap : Gap (w 0) z A
  small : 32*A < 4
  initial : A ≤ 1/L R^2
  cap : 1/L R^2 ≤ 1/16
  fine : fineCut R ≤ A
  constant : 1 ≤ K
  shape : Shape (w 0) z K
  final : Fits X T z (1/L R^2) (width X z A (1/L R^2) T)

structure Series (V : ℕ → Field) (w u X : Field) (T z A : ℝ) : Prop where
  transport : ∀ n, Transport (V n) u 0 T
  carry : ∀ n t, t ∈ Icc 0 T →
    Carried X t (insertAt (w 0) z (radius A n)) (V n t)

variable {w u X : Field} {T z R A K t : ℝ} {V : ℕ → Field}

def currentIndex (X : Field) (z R A t : ℝ) := index X z A (1/L R^2) t
def activeProfile (V : ℕ → Field) (X : Field) (z R A t : ℝ) := V (currentIndex X z R A t) t

namespace Insertion
variable (h : Insertion w u X T z R A K)
include h

theorem flow : RegularFlow w u X T := h.spread.flow

theorem gap_at (n : ℕ) : Gap (w 0) z (radius A n) :=
  h.gap.shrink (radius_pos h.gap.pos n) (radius_le h.gap.pos.le n)

theorem exists_series : ∃ V, Series V w u X T z A := by
  choose V ht hv using (fun n => Characteristics.extension h.flow (h.gap_at n).smooth)
  exact ⟨V,ht,hv⟩

theorem start : currentIndex X z R A 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply index_le
  rw [show radius A 0 = A by simp [radius]]
  have hh := h.flow.initial_jets.1
  have ha := h.gap.pos
  refine ⟨⟨by positivity,?_⟩,by rw [hh,one_mul]; exact h.initial⟩
  intro s hs x _
  norm_num [le_antisymm hs.2 hs.1,hh]

theorem mono : MonotoneOn (currentIndex X z R A) (Icc 0 T) :=
  (schedule h.spread.expands h.final h.gap.pos).2.1

theorem fits (ht : t ∈ Icc 0 T) {n : ℕ} (hn : currentIndex X z R A t ≤ n) :
    Fits X t z (1/L R^2) (radius A n) :=
  ((schedule h.spread.expands h.final h.gap.pos).1 t ht).smaller
    (h.flow.shrink ht) (radius_pos h.gap.pos _).le (radius_anti h.gap.pos.le hn)

theorem at_index (s : Series V w u X T z A)
    (ht : t ∈ Icc 0 T) {n : ℕ} (hn : currentIndex X z R A t ≤ n) :
    Shaped w u X t z (radius A n) (V n t) K := by
  have hf := h.fits ht hn
  exact ⟨⟨h.flow.shrink ht,h.gap_at n,hf.2.trans h.cap,hf.1,s.carry n t ht⟩,
    by linarith only [h.small,radius_le h.gap.pos.le n],h.shape,h.constant⟩

theorem now (s : Series V w u X T z A) (ht : t ∈ Icc 0 T) :
    Shaped w u X t z (width X z A (1/L R^2) t) (activeProfile V X z R A t) K :=
  h.at_index s ht le_rfl

end Insertion
end DeGregorio.Material

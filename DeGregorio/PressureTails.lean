module
public import DeGregorio.PressureDerivatives

/-!
# The odd-weight formula for the pressure

Summing first over tail thresholds is a finite calculation for each
ordered pair of frequencies. Doing this for the absolute values as well
proves that changing the order of the three sums is legitimate.
-/

@[expose] public section
noncomputable section
open Finset
namespace DeGregorio.Pressure

private def weight (k : ℕ) := 2 * (2 * (k : ℝ) + 1)

private def layer (r : ℕ) (v : ℝ) (k : ℕ) := if k < r then weight k * v else 0

private theorem layers (r : ℕ) (v : ℝ) :
    Summable (layer r v) ∧ ∑' k, layer r v k = 2 * (r : ℝ) ^ 2 * v := by
  have hs : ∀ k ∉ range r, layer r v k = 0 := by
    intro k hk
    simp [layer, show ¬ k < r from mt mem_range.mpr hk]
  refine ⟨summable_of_ne_finset_zero hs, ?_⟩
  rw [tsum_eq_sum hs, sum_congr (g := fun k => weight k * v) rfl
    (fun k hk => by simp [layer, mem_range.mp hk]), ← sum_mul]
  congr 1
  clear hs
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, weight, Nat.cast_succ]
    ring

private def sheet (a b : ℕ → ℝ) (z : ℕ × ℕ) :=
  layer (min z.1 z.2) (a z.1 * a z.2 + b z.1 * b z.2)

private theorem abs_sheet (a b : ℕ → ℝ) (z : ℕ × ℕ) :
    Summable (fun k => |sheet a b z k|) ∧ ∑' k, |sheet a b z k| = |P₀ a b z| := by
  have he : (fun k => |sheet a b z k|) =
      layer (min z.1 z.2) |a z.1 * a z.2 + b z.1 * b z.2| := by
    funext k
    unfold sheet layer
    split
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ weight k by unfold weight; positivity)]
    · rw [abs_zero]
  rw [he, P₀, valEntry, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ 2 * ((min z.1 z.2 : ℕ) : ℝ) ^ 2)]
  exact layers _ _

private theorem sheets {a b : ℕ → ℝ} (h : Summable (P₀ a b)) :
    Summable (Function.uncurry (sheet a b)) := by
  apply summable_abs_iff.mp
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨?_, ?_⟩
  · exact fun z => (abs_sheet a b z).1
  · exact h.abs.congr fun z => (abs_sheet a b z).2.symm

def cut (a : ℕ → ℝ) (k n : ℕ) := if k < n then a n else 0

private theorem sum_cut {a : ℕ → ℝ} (ha : Summable a) (k : ℕ) :
    Summable (fun n => ‖cut a k n‖) := by
  refine .of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ha.abs
  rw [Real.norm_eq_abs, cut]
  split
  · exact le_rfl
  · simp

def oddTerm (a b : ℕ → ℝ) (k : ℕ) :=
  2 * (2 * (k : ℝ) + 1) * ((∑' n, cut a k n) ^ 2 + (∑' n, cut b k n) ^ 2)

private theorem row {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) (k : ℕ) :
    ∑' z, sheet a b z k = oddTerm a b k := by
  have ea := sum_cut ha k
  have eb := sum_cut hb k
  rw [oddTerm, sq, sq, tsum_mul_tsum_of_summable_norm ea ea, tsum_mul_tsum_of_summable_norm eb eb,
    ← (summable_mul_of_summable_norm ea ea).tsum_add (summable_mul_of_summable_norm eb eb),
    ← tsum_mul_left]
  refine tsum_congr (fun z => ?_)
  simp only [sheet, layer, weight, cut, lt_min_iff]
  by_cases h : k < z.1 <;> by_cases g : k < z.2 <;> simp [h,g]

theorem odd_formula {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (h : Summable (P₀ a b)) :
    Summable (oddTerm a b) ∧ (∑' k, oddTerm a b k) = ∑' z, P₀ a b z := by
  have hs := sheets h
  have he : oddTerm a b = fun k => ∑' z, sheet a b z k := funext (fun k => (row ha hb k).symm)
  rw [he]
  exact ⟨hs.prod_symm.prod, hs.tsum_comm.trans (tsum_congr fun z => (layers _ _).2)⟩

theorem Rotation.unweighted {a b : Modes} {c : ℕ → ℝ} (h : Rotation a b c) (x : ℝ) :
    Summable (atPoint a x) ∧ Summable (atPoint b x) := by
  have hle (n : ℕ) : |a n x| + |b n x| ≤ envelope c n := by
    have hc : 0 ≤ c n := le_trans (by positivity) (h.bound x n)
    exact (h.bound x n).trans (le_mul_of_one_le_left hc
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (1 + (n : ℝ)) ^ 2))
  exact ⟨.of_norm_bounded h.weight (fun n => by
    rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hle n)),
    .of_norm_bounded h.weight (fun n => by
    rw [Real.norm_eq_abs]; exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hle n))⟩

def oddPressure (a b : Modes) (x : ℝ) := ∑' k, oddTerm (atPoint a x) (atPoint b x) k

theorem Rotation.tails {a b : Modes} {c : ℕ → ℝ} (h : Rotation a b c) :
    oddPressure a b = pressure a b := by
  funext x
  exact (odd_formula (h.unweighted x).1 (h.unweighted x).2
    (.of_norm_bounded h.majorant (fun z => (h.pair x z).1))).2

end DeGregorio.Pressure

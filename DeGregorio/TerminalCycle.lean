module
public import DeGregorio.LongRayMass
public import DeGregorio.LocalClosure

/-! # The assignment on a hypothetical terminal interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Crossing Material


variable {w u X : Field} {T c K₀ K₁ a t r : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "J" => exceptional w X T
local notation "R" => scaleAt w X c K₀ K₁
variable (p : Cycle (w 0) (exceptional w X T) a) {V : ℝ → ℝ}

include b

theorem base_pattern : Pattern (w 0) J := by
  refine ⟨b.datum,b.before.sparse b.short,fun x => ?_⟩
  simpa only [neg_smul,one_smul,sub_neg_eq_add] using b.before.exceptional_shift (-1) x

theorem choose_cycle (h : Critical w u X T) : ∃ a, Cycle (w 0) J a := by
  have hp := base_pattern b
  obtain ⟨a,ha,he⟩ := hp.cut (Closure.transitions b h)
  exact ⟨a,hp,ha,he⟩

omit b in
theorem center_kind : ∀ i ∈ p.up, i ∈ centers (w 0) J :=
  fun _ hi => .inl (p.mark.mp hi).1

theorem time_frame (ht : t ∈ Ico 0 T) : Transport (w 0) (w t) (X t) :=
  Transport.atTime b.before ht

include p in
omit b in
theorem start_zero : w 0 a = 0 := endpoint_zero p.start.1

include p in
theorem omitted_cap :
    ∃ W, 1 ≤ W ∧ ∀ s ∈ Ico 0 T, ∀ z, |rest (w s) (X s '' J) z| ≤ W := by
  obtain ⟨W,hw,ho⟩ := b.before.covered b.short
  exact ⟨max 1 W,le_max_left ..,fun s hs z =>
    (p.discarded (time_frame b hs) hw (fun x hx => ho x hx s hs) z).trans (le_max_right ..)⟩

theorem linear (ht : t ∈ Ico 0 T) (hr : current w X c K₀ K₁ t ≤ r) {z : ℝ}
    (hz : w 0 z = 0) (y : ℝ) :
    |w t y| ≤ |y-X t z| * r := by
  have g := b.level_at ht
  exact (g.data.linear (((time_frame b ht).roots _).mpr hz) y).1.trans
    (mul_le_mul_of_nonneg_left (g.available.trans hr) (abs_nonneg _))

theorem ray_gain (hv : Controls w X T c K₀ K₁ p.up V) :
    ∃ C, 1 ≤ C ∧ ∀ t ∈ Ico 0 T, ∀ r, current w X c K₀ K₁ t ≤ r →
      ∀ i : p.Index, Boost.MassBound (w t) (X t i) (C * L r * √(V t)) := by
  obtain ⟨M,hM,h⟩ := b.before.sign_cover b.short
  have hz (i : p.Index) := endpoint_zero (p.kept i).1
  choose n hn using (fun i : p.Index => h i (hz i))
  let C := 1 + ∑ i : p.Index, Boost.amplitude M (n i)
  have ha i := zero_le_one.trans (Boost.amplitude_one M (n i))
  refine ⟨C,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ha i),?_⟩
  intro t ht r hr i ε hε y hy
  have h₀ := (b.current_le ht).1
  have h₁ := hv.level _ ht
  have h₂ := Boost.three_halves (b.before.w_data ht) (hn i t ht) h₀ hr h₁
    (hv.rays i i.property t ht) (linear b ht le_rfl (hz i)) ε hε y hy
  have hl := zero_le_one.trans (Closure.one_log (h₀.trans hr))
  refine h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hl) (sqrt_nonneg _)) (mul_nonneg hy.1.le (sqrt_nonneg _)))
  exact (Finset.single_le_sum (f:=fun i : p.Index => Boost.amplitude M (n i))
    (fun i _ => ha i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

end DeGregorio.Local

module
public import DeGregorio.ExpandBand
public import DeGregorio.FlowArcs

/-! # Bilateral control on an entire material interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow

/-- Distortion control on the full past, centered at a fixed label. -/
structure Band (X : Field) (T z r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound : ∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ r →
    dx X t z / 2 ≤ dx X t y ∧ dx X t y ≤ 2 * dx X t z

variable {w u X : Field} {T z r s a : ℝ}

theorem Band.shrink (b : Band X T z r) (hs : s ≤ T) (ha : 0 ≤ a) (hle : a ≤ r) :
    Band X s z a :=
  ⟨ha,fun t ht y hy => b.bound t (Icc_subset_Icc_right hs ht) y (hy.trans hle)⟩

/-- Integral version of the transfer argument. -/
theorem transfer (h : RegularFlow w u X T) (hr : 0 ≤ r)
    (hg : ∀ y, |y-z| ≤ r →
      (∀ t ∈ Icc 0 T, |X t y-X t z| ≤ 2 * dx X t z * |y-z|) →
      (∫ t in (0:ℝ)..T, |dx u t (X t y)-dx u t (X t z)|) ≤ 1/8) :
    Band X T z r ∧ ∀ y, |y-z| ≤ r →
      (∫ t in (0:ℝ)..T, |dx u t (X t y)-dx u t (X t z)|) ≤ 1/8 := by
  have hu := h.band hr hg
  have hl (y : ℝ) (hy : |y-z| ≤ r) := hg y hy (by
    intro t ht
    obtain ⟨b,hb,he⟩ := (h.shrink ht).label_dist z y
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (hu t ht b ((RegularFlow.inner_label hb).trans hy)).le (abs_nonneg _))
  refine ⟨⟨hr,fun t ht y hy => ⟨?_,(hu t ht y hy).le⟩⟩,hl⟩
  have he := (h.shrink ht).jac_close (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    ((h.log_until z y ht).trans (hl y hy))
  linarith only [(abs_le.mp he).1,(h.shrink ht).jac_pos z]

namespace Band
variable (b : Band X T z r) (h : RegularFlow w u X T)
include b h

theorem separation {x y : ℝ} (hx : |x-z| ≤ r) (hy : |y-z| ≤ r) :
    dx X T z / 2 * |x-y| ≤ |X T x-X T y| ∧
    |X T x-X T y| ≤ 2 * dx X T z * |x-y| := by
  obtain ⟨c,hc,he⟩ := h.label_dist y x
  have hh : |c-z| ≤ r := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp hy
    rcases mem_uIcc.mp hc with ⟨h₅,h₆⟩|⟨h₅,h₆⟩ <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨hl,hu⟩ := b.bound T (right_mem_Icc.mpr h.time) c hh
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right hl (abs_nonneg _),
    mul_le_mul_of_nonneg_right hu (abs_nonneg _)⟩

theorem image {x : ℝ} (hx : |x-z| ≤ r) :
    dx X T z / 2 * |x-z| ≤ |X T x-X T z| ∧
    |X T x-X T z| ≤ 2 * dx X T z * |x-z| :=
  b.separation h hx (by simpa using b.nonneg)

theorem preimage {y : ℝ} (hy : |X T y-X T z| ≤ dx X T z / 2 * r) : |y-z| ≤ r := by
  have hp := b.nonneg
  rw [abs_le]
  constructor
  · by_contra! he
    have hl := h.increasing (show y < z-r by linarith)
    have hr : |z-r-z| = r := by rw [show z-r-z = -r by ring,abs_neg,abs_of_nonneg hp]
    have hv := (b.image h hr.le).1
    rw [hr,abs_of_nonpos (sub_nonpos.mpr (h.increasing.monotone (sub_le_self _ hp)))] at hv
    linarith only [hv,hl,(abs_le.mp hy).1]
  by_contra! he
  have hl := h.increasing (show z+r < y by linarith)
  have hr : |z+r-z| = r := by simp [abs_of_nonneg hp]
  have hv := (b.image h hr.le).1
  rw [hr,abs_of_nonneg (sub_nonneg.mpr (h.increasing.monotone (le_add_of_nonneg_right hp)))] at hv
  linarith only [hv,hl,(abs_le.mp hy).2]

theorem covers {x : ℝ} (hx : |x-X T z| ≤ dx X T z / 2 * r) :
    ∃ y, |y-z| ≤ r ∧ X T y = x := by
  obtain ⟨y,rfl⟩ := h.onto x
  exact ⟨y,b.preimage h hx,rfl⟩

end Band
end DeGregorio.Material

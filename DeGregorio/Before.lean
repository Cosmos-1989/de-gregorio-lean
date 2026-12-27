module
public import DeGregorio.TrajectoryBounds

/-!
# A flow on a half-open interval

The physical fields on [0,T) need only have smooth representatives
on each closed subinterval. No extension through T, and no single
uniform bound for the representatives, is postulated.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio
open Flow Flat

structure Segment (w u X : Field) (t : ℝ) where
  W : Field
  U : Field
  Y : Field
  regular : RegularFlow W U Y t
  hw : ∀ s ∈ Icc 0 t, W s = w s
  hu : ∀ s ∈ Icc 0 t, U s = u s
  hx : ∀ s ∈ Icc 0 t, Y s = X s

structure Before (w u X : Field) (T : ℝ) : Prop where
  pos : 0 < T
  segment : ∀ t ∈ Ico 0 T, Nonempty (Segment w u X t)

namespace Segment
variable {w u X : Field} {t T : ℝ} (p : Segment w u X t)

theorem w₀ : p.W 0 = w 0 := p.hw _ (left_mem_Icc.mpr p.regular.time)
theorem u₀ : p.U 0 = u 0 := p.hu _ (left_mem_Icc.mpr p.regular.time)
theorem x₀ : p.Y 0 = X 0 := p.hx _ (left_mem_Icc.mpr p.regular.time)
theorem w_end : p.W t = w t := p.hw _ (right_mem_Icc.mpr p.regular.time)
theorem u_end : p.U t = u t := p.hu _ (right_mem_Icc.mpr p.regular.time)
theorem x_end : p.Y t = X t := p.hx _ (right_mem_Icc.mpr p.regular.time)
theorem q₀ : dx p.U 0 = dx u 0 := by change deriv (p.U 0) = _; rw [p.u₀]; rfl
theorem k_eq : K p.W = K w := by rw [K, p.w₀]; rfl

theorem short (ht : t ≤ T) (h : Short w T) : Short p.W t := by
  unfold Short
  rw [p.w₀, p.k_eq]
  exact h.shrink ht

theorem high_at {x : ℝ} (h : high u X x t (2 * K w)) : high p.U p.Y x t (2 * K p.W) := by
  intro s hs
  rw [dx, p.hu s hs, p.hx s hs, p.k_eq]
  exact h s hs

end Segment

namespace Before
variable {w u X : Field} {T : ℝ} (h : Before w u X T)
include h

theorem w_data {s : ℝ} (hs : s ∈ Ico 0 T) : SmoothDatum (w s) := by
  obtain ⟨p⟩ := h.segment s hs
  rw [← p.w_end]
  exact p.regular.final.w_data

theorem u_data {s : ℝ} (hs : s ∈ Ico 0 T) : SmoothDatum (u s) := by
  obtain ⟨p⟩ := h.segment s hs
  rw [← p.u_end]
  exact p.regular.final.u_data

theorem label_data {s : ℝ} (hs : s ∈ Ico 0 T) : Continuous (X s) := by
  obtain ⟨p⟩ := h.segment s hs
  rw [← p.x_end]
  exact (p.regular.final.smooth.space s).continuous

theorem compact_bound {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ M, ∀ s ∈ Icc 0 t, ∀ x, |w s x| ≤ M := by
  obtain ⟨p⟩ := h.segment t ht
  obtain ⟨M,hM⟩ := spatial_bound p.regular.final.hw p.regular.final.pw t
  exact ⟨M, fun s hs => by rw [← p.hw s hs]; exact hM s hs⟩

theorem advect {t : ℝ} (ht : t ∈ Ico 0 T) (x : ℝ) : w t (X t x) = w 0 x * dx X t x := by
  obtain ⟨p⟩ := h.segment t ht
  have he := p.regular.advect x
  simp only [dx, p.w_end, p.x_end, p.w₀] at he
  exact he

theorem periodic {t : ℝ} (ht : t ∈ Ico 0 T) :
    Function.Periodic (fun x => w t (X t x)) (2 * π) := by
  obtain ⟨p⟩ := h.segment t ht
  intro x
  change w t (X t (x + 2 * π)) = w t (X t x)
  rw [← p.w_end, ← p.x_end, p.regular.lift, p.regular.final.pw t]

end Before
end DeGregorio

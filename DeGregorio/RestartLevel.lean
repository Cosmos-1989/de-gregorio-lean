module
public import DeGregorio.CenterCover
public import DeGregorio.ActiveLevel

/-! # A single Fisher level on the last half-open time interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio
open Fisher Material


structure Restart (w u X : Field) (T c K₀ K₁ : ℝ) : Prop where
  before : Before w u X T
  short : Short w T
  root : w 0 c = 0
  big : exp 1 ≤ K₀
  coefficient : Fisher.coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁

def scaleAt (w X : Field) (c K₀ K₁ : ℝ) := running (current w X c K₀ K₁)
def startCost (u : Field) := supNorm (dx u 0)

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)

theorem Segment.levels_eq (p : Segment w u X t) (c K₀ K₁ : ℝ) :
    EqOn (current p.W p.Y c K₀ K₁) (current w X c K₀ K₁) (Icc 0 t) := by
  intro s hs
  rw [current,current,p.hw s hs,p.hx s hs]

theorem Segment.maximum_eq (p : Segment w u X t) (c K₀ K₁ : ℝ) :
    EqOn (scaleAt p.W p.Y c K₀ K₁) (scaleAt w X c K₀ K₁) (Icc 0 t) := by
  intro s hs
  rw [scaleAt,scaleAt,running,running,
    Set.EqOn.image_eq ((p.levels_eq c K₀ K₁).mono (Icc_subset_Icc_right hs.2))]

namespace Restart
include b

theorem datum : SmoothDatum (w 0) := b.before.w_data (left_mem_Ico.mpr b.before.pos)

theorem initial (x : ℝ) : |dx u 0 x| ≤ startCost u := by
  have hh := (b.before.u_data (left_mem_Ico.mpr b.before.pos)).derivative
  exact supNorm_bound hh.1.continuous hh.2 x

theorem active {z : ℝ} (hz : z ∈ exceptional w X T) (ht : t ∈ Ico 0 T) :
    1 ≤ dx u t (X t z) := by
  have hh := b.before.exceptional_high b.short hz ht
  have hk : 1 ≤ Flat.K w := Flat.threshold_bound _
  linarith only [hh,hk]

theorem stage (ht : t ∈ Ico 0 T) (p : Segment w u X t) :
    Stage p.W p.U p.Y t (startCost u) (scaleAt w X c K₀ K₁ t) := by
  rw [← p.maximum_eq c K₀ K₁ (right_mem_Icc.mpr ht.1)]
  exact stage_level p.regular (p.short ht.2.le b.short) (by rw [p.w₀]; exact b.root)
    b.big (by rw [p.w₀]; exact b.coefficient)
    (fun z _ => by rw [p.q₀]; exact b.initial z)

theorem spread {z : ℝ} (hz : z ∈ exceptional w X T) (ht : t ∈ Ico 0 T)
    (p : Segment w u X t) (hr : 1024 ≤ scaleAt w X c K₀ K₁ t)
    (hc : 4*chargeSum (w 0) c ≤ scaleAt w X c K₀ K₁ t) :
    Spread p.W p.U p.Y t z (scaleAt w X c K₀ K₁ t) := by
  have hz' : p.W 0 c = 0 := by rw [p.w₀]; exact b.root
  refine ⟨⟨p.regular,p.short ht.2.le b.short,?_⟩,hr,available_of_level p.regular hz'
    b.big (show Fisher.coefficient (p.W 0) c (supNorm (deriv (p.W 0))) ≤ K₁ by
      rw [p.w₀]; exact b.coefficient) (p.maximum_eq c K₀ K₁ (right_mem_Icc.mpr ht.1)).le
    (by rwa [p.w₀])⟩
  intro s hs
  rw [dx,p.hu _ hs,p.hx _ hs]
  exact b.active hz ⟨hs.1,hs.2.trans_lt ht.2⟩

end Restart
end DeGregorio

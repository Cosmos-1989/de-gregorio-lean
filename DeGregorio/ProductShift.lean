module
public import DeGregorio.QuadrantSlices
public import DeGregorio.OrientedMoment

/-! # Translating and reflecting an integrable majorant in the plane -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment


def place (x ε r : ℝ) := x + ε*r

def rectangle (x ε y σ : ℝ) (p : ℝ × ℝ) := (place x ε p.1, place y σ p.2)

variable {ε σ : ℝ} (he : direction ε) (hs : direction σ)
include he

theorem place_map (x : ℝ) : MeasurePreserving (place x ε) volume volume := by
  rcases he with rfl|rfl
  · unfold place; simpa only [one_mul] using! measurePreserving_add_left volume x
  have h := (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  unfold place
  simpa only [neg_one_mul,Function.comp_def] using! h

theorem place_emb (x : ℝ) : MeasurableEmbedding (place x ε) := by
  apply Continuous.measurableEmbedding (by unfold place; fun_prop)
  have h : ε ≠ 0 := by rcases he with rfl|rfl <;> norm_num
  intro r s hr
  exact mul_left_cancel₀ h (add_left_cancel hr)

include hs

theorem rectangle_map (x y : ℝ) :
    MeasurePreserving (rectangle x ε y σ) plane plane :=
  (place_map he x).prod (place_map hs y)

theorem rectangle_emb (x y : ℝ) :
    MeasurableEmbedding (rectangle x ε y σ) :=
  (place_emb he x).prodMap (place_emb hs y)

theorem translated {G : ℝ × ℝ → ℝ} (hg : Integrable G plane) (hn : ∀ p, 0 ≤ G p) (x y : ℝ) :
    Integrable (G ∘ rectangle x ε y σ) quadrant ∧
      (∫ p, G (rectangle x ε y σ p) ∂quadrant) ≤ ∫ p, G p ∂plane := by
  have hp := rectangle_map he hs x y
  have hb := rectangle_emb he hs x y
  have hi := (hp.integrable_comp_emb hb).mpr hg
  have hm : quadrant ≤ plane := by
    rw [show quadrant = plane.restrict (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) from Measure.prod_restrict _ _]
    exact Measure.restrict_le_self
  exact ⟨hi.mono_measure hm,(integral_mono_measure hm
    (Eventually.of_forall fun p => hn _) hi).trans_eq (hp.integral_comp hb G)⟩

end DeGregorio.Local

module
public import DeGregorio.EndpointPropagation

/-!
# Uniform expansion around a flat label

The constants are chosen before the regular flow, interval of labels,
flat point and test time. The flat label can be anywhere in the closed
arc. The application in Section 4 uses one of its endpoints.
-/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flat

def Control (w u X : Field) (a b T B : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
    K w ≤ dx u t (X t x) ∧ (b-a)^50 * dx X t x ≤ B ∧
    |w t (X t x)| ≤ B * (b-a)^250

theorem controlled {w u X : Field} {a b T C M B : ℝ} (h : Window w u X a b T)
    (hi : Initial w u a b C) (hb : FlatBounds w a b M)
    (h₁ : stretchCost C ≤ B) (h₂ : M * stretchCost C ≤ B) :
    Control w u X a b T B := by
  intro t ht x hx
  refine ⟨h.large t ht x hx, ((h.restrict ht).expansion hi x hx).trans h₁,
    ((h.restrict ht).improved hi hb.nonneg hx (hb.value x hx)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right h₂ (pow_nonneg (sub_nonneg.mpr h.pos.le) _)

def RadiusFor (f q : ℝ → ℝ) (L B : ℝ) : Prop :=
  ∀ {w u X : Field} {T a b z : ℝ}, RegularFlow w u X T → w 0 = f → dx u 0 = q →
    T ≤ horizon (Fourier.mean (w 0)) → a < b → b - a ≤ L →
    z ∈ Icc a b → Vanishes (w 0) z → Endpoints w u X a b T → Control w u X a b T B

theorem uniform_expansion (f q : ℝ → ℝ) :
    ∃ L ∈ Ioc (0 : ℝ) 1, ∃ B > 0, RadiusFor f q L B := by
  let C := secondBound q
  let M := flatConstant f 300
  have hc : 0 ≤ C := by unfold C secondBound; positivity
  have hm : 0 ≤ M := le_max_left _ _
  have hj := (scale_costs hc).1
  obtain ⟨L,hL,hsc⟩ := small_scale (threshold_bound (Fourier.mean f)) C M (firstBound q)
  refine ⟨L,hL,1 + stretchCost C + M * stretchCost C, by positivity, ?_⟩
  intro w u X T a b z h hw hq ht hab hl hz hv he
  have hb : FlatBounds w a b M := by
    unfold M
    rw [← hw]
    exact flat_bounds h.first.w_data hz hv
  have hs : SmallScale (K w) C M (firstBound (dx u 0)) (b-a) := by
    rw [K, hw, hq]
    exact hsc _ ⟨sub_nonneg.mpr hab.le, hl⟩
  have hi : Initial w u a b C := by
    refine ⟨hc, ?_, fun x hx => (hb.forcing x hx).trans hs.force⟩
    intro x _
    unfold C
    rw [← hq]
    exact second_bound (q := dx u 0) h.first.u_data.derivative x
  exact controlled (propagate h ht hab (hl.trans hL.2) hi hb hs he) hi hb
    (by linarith only [mul_nonneg hm hj]) (by linarith only [hj])

end DeGregorio.Flat

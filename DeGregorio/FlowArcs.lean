module
public import DeGregorio.Lift
public import DeGregorio.FisherForms

/-!
# Transporting a full family of sign arcs

The displacement of the lift is periodic and bounded. This supplies
surjectivity, including for periods whose endpoints move with the flow.
-/

@[expose] public section
noncomputable section
open Real Set
namespace DeGregorio.RegularFlow
open Fisher
variable {w u X : Field} {T a b : ℝ} (h : RegularFlow w u X T)
include h

theorem onto : Function.Surjective (X T) := by
  let D := fun x => X T x - x
  have hp : Function.Periodic D (2*π) := by
    intro x
    simp only [D,h.lift,add_sub_add_right_eq_sub]
  have hx := (h.final.smooth.space T).continuous
  have hc : Continuous D := hx.sub continuous_id
  let M := supNorm D
  have hb (x : ℝ) : |X T x - x| ≤ M := supNorm_bound hc hp x
  have hm := (abs_nonneg _).trans (hb 0)
  intro y
  have hl : y-M ≤ y+M := by linarith only [hm]
  have hy : y ∈ Icc (X T (y-M)) (X T (y+M)) :=
    ⟨by linarith only [(abs_le.mp (hb (y-M))).2],by linarith only [(abs_le.mp (hb (y+M))).1]⟩
  obtain ⟨x,_,he⟩ := intermediate_value_Icc hl hx.continuousOn hy
  exact ⟨x,he⟩

theorem zero_iff (x : ℝ) : w T (X T x) = 0 ↔ w 0 x = 0 := by
  rw [h.advect,mul_eq_zero,or_iff_left (h.jac_pos x).ne']

theorem root_slope (hx : w 0 a = 0) :
    deriv (w T) (X T a) = deriv (w 0) a := by
  change dx w T (X T a) = dx w 0 a
  rw [h.transported_slope,hx,zero_mul,add_zero]

theorem arc_iff : SignArc (w T) (X T a) (X T b) ↔ SignArc (w 0) a b := by
  constructor
  · intro k
    refine ⟨h.increasing.lt_iff_lt.mp k.length,(h.zero_iff _).mp k.left,
      (h.zero_iff _).mp k.right,?_⟩
    exact fun x hx he => k.interior (X T x) ⟨h.increasing hx.1,h.increasing hx.2⟩
      ((h.zero_iff x).mpr he)
  intro k
  refine ⟨h.increasing k.length,(h.zero_iff _).mpr k.left,(h.zero_iff _).mpr k.right,?_⟩
  intro y hy he
  obtain ⟨x,rfl⟩ := h.onto y
  exact k.interior x ⟨h.increasing.lt_iff_lt.mp hy.1,h.increasing.lt_iff_lt.mp hy.2⟩
    ((h.zero_iff x).mp he)

theorem period_iff :
    X T a ∈ Ico (X T b) (X T b+2*π) ↔ a ∈ Ico b (b+2*π) := by
  rw [← h.lift,mem_Ico,mem_Ico,h.increasing.le_iff_le,h.increasing.lt_iff_lt]

def arcMap (c : ℝ) (z : Arcs (w 0) c) : Arcs (w T) (X T c) :=
  ⟨(X T z.val.1,X T z.val.2),h.arc_iff.mpr z.property.1,h.period_iff.mpr z.property.2⟩

theorem arc_bijective (c : ℝ) : Function.Bijective (h.arcMap c) := by
  constructor
  · intro z t he
    have hv := congrArg (fun p : Arcs (w T) (X T c) => p.val) he
    exact Subtype.ext (Prod.ext (h.increasing.injective (congrArg Prod.fst hv))
      (h.increasing.injective (congrArg Prod.snd hv)))
  rintro ⟨⟨l,r⟩,k,hk⟩
  obtain ⟨a,rfl⟩ := h.onto l
  obtain ⟨b,rfl⟩ := h.onto r
  exact ⟨⟨(a,b),h.arc_iff.mp k,h.period_iff.mp hk⟩,rfl⟩

def arcEquiv (c : ℝ) : Arcs (w 0) c ≃ Arcs (w T) (X T c) :=
  Equiv.ofBijective _ (h.arc_bijective c)

theorem conserved_charge (c : ℝ) : chargeSum (w T) (X T c) = chargeSum (w 0) c := by
  rw [chargeSum,chargeSum,← (h.arcEquiv c).tsum_eq]
  apply tsum_congr
  intro z
  change entropy |deriv (w T) (X T z.val.1)| + entropy |deriv (w T) (X T z.val.2)| = _
  rw [h.root_slope z.property.1.left,h.root_slope z.property.1.right]

end DeGregorio.RegularFlow

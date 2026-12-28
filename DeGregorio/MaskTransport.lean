module
public import DeGregorio.ArcMask

/-! # A principal arc remains principal under transport -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Gaps Crossing


structure Transport (f g Y : ℝ → ℝ) : Prop where
  smooth : SmoothDatum g
  inc : StrictMono Y
  onto : Function.Surjective Y
  lift : ∀ x, Y (x+2*π) = Y x+2*π
  roots : ∀ x, g (Y x) = 0 ↔ f x = 0
  signs : ∀ x, Real.sign (f x) = Real.sign (g (Y x))
  arcs : ∀ l r, SignArc g (Y l) (Y r) ↔ SignArc f l r
  slopes : ∀ x, f x = 0 → deriv g (Y x) = deriv f x

namespace Transport
variable {w u X : Field} {T t : ℝ}

theorem closed (h : RegularFlow w u X T) : Transport (w 0) (w T) (X T) :=
  ⟨h.profile_final,h.increasing,h.onto,h.lift,h.zero_iff,carried_sign h,
    fun _ _ => h.arc_iff,fun _ he => h.root_slope he⟩

theorem atTime (h : Before w u X T) (ht : t ∈ Ico 0 T) :
    Transport (w 0) (w t) (X t) := by
  obtain ⟨p⟩ := h.segment t ht
  rw [← p.w₀,← p.w_end,← p.x_end]
  exact closed p.regular

variable {f g Y : ℝ → ℝ} {E : Set ℝ} {a b x y z : ℝ} (h : Transport f g Y)

include h

theorem mem : Y x ∈ Y '' E ↔ x ∈ E := h.inc.injective.mem_set_image

theorem inside : Y x ∈ Ioo (Y a) (Y b) ↔ x ∈ Ioo a b :=
  and_congr h.inc.lt_iff_lt h.inc.lt_iff_lt

theorem period : Y x ∈ Ioo (Y a) (Y a+2*π) ↔ x ∈ Ioo a (a+2*π) := by
  rw [← h.lift,h.inside]

theorem incident_iff :
    (Y x,Y y) ∈ incident g (Y '' E) ↔ (x,y) ∈ incident f E :=
  and_congr (h.arcs x y) (or_congr h.mem h.mem)

theorem primary : principal g (Y '' E) (Y x) ↔ principal f E x := by
  constructor
  · rintro ⟨l,r,hi,ha⟩
    obtain ⟨a,rfl⟩ := h.onto l
    obtain ⟨b,rfl⟩ := h.onto r
    exact ⟨a,b,h.incident_iff.mp hi,h.inside.mp ha⟩
  rintro ⟨l,r,hi,ha⟩
  exact ⟨Y l,Y r,h.incident_iff.mpr hi,h.inside.mpr ha⟩

theorem pattern (p : Pattern f E) : Pattern g (Y '' E) := by
  refine ⟨h.smooth,?_,?_⟩
  · intro v w
    obtain ⟨l,rfl⟩ := h.onto v
    obtain ⟨r,rfl⟩ := h.onto w
    refine ((p.sparse l r).image Y).subset ?_
    rintro z ⟨⟨x,hx,rfl⟩,hl,hr⟩
    exact ⟨x,⟨hx,h.inc.le_iff_le.mp hl,h.inc.le_iff_le.mp hr⟩,rfl⟩
  intro v
  obtain ⟨x,rfl⟩ := h.onto v
  rw [← h.lift,h.mem,h.mem,p.period]

theorem core_sign (hx : core g (Y '' E) (Y x) ≠ 0) :
    principal f E x ∧ Real.sign (f x) = Real.sign (core g (Y '' E) (Y x)) :=
  ⟨h.primary.mp (core_ne hx),by rw [core_eq (core_ne hx),h.signs]⟩

end Transport
end DeGregorio.Local

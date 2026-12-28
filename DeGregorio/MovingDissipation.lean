module
public import DeGregorio.TrueCost

/-! # Joint measurability of the moving ray energy -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

open scoped ENNReal

theorem measurable_D {α : Type*} [MeasurableSpace α] {f : α → ℝ → ℝ}
    (h : Measurable (Function.uncurry f)) : Measurable (fun a => D (f a)) := by
  unfold D
  apply Measurable.lintegral_prod_right
  change Measurable (fun x : α × ℝ => ∫⁻ v : ℝ,
    ENNReal.ofReal ((f x.1 x.2 - f x.1 v)^2 * k (x.2-v)))
  apply Measurable.lintegral_prod_right
  let G := fun p : (α × ℝ) × ℝ => (p.1.1,p.1.2)
  let H := fun p : (α × ℝ) × ℝ => (p.1.1,p.2)
  have hg := h.comp (show Measurable G by unfold G; fun_prop)
  have hh := h.comp (show Measurable H by unfold H; fun_prop)
  exact (((hg.sub hh).pow_const 2).mul (show Measurable (fun p : (α × ℝ) × ℝ =>
    k (p.1.2-p.2)) by unfold k; fun_prop)).ennreal_ofReal

theorem joint_profile {α : Type*} [TopologicalSpace α] {g : α → ℝ → ℝ}
    (h : Continuous (Function.uncurry g)) (p : ℝ) :
    Continuous (Function.uncurry fun a => profile p (g a)) := by
  have hc : Continuous (Function.uncurry fun x : α × ℝ => g x.1) :=
    h.comp (f := fun y : (α × ℝ) × ℝ => (y.1.1,y.2)) (by fun_prop)
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ:=volume) (a₀:=0) (f:=fun x : α × ℝ => g x.1) hc (continuous_snd.rexp)
  exact hi.div (continuous_snd.rexp.rpow_const (fun x => .inl (exp_pos _).ne'))
    (fun x => (rpow_pos_of_pos (exp_pos _) p).ne')

theorem measurable_dissipation {w : Field} (h : Continuous (Function.uncurry w)) :
    Measurable (fun t => dissipation (w t)) := by
  have h₁ : Continuous (Function.uncurry (fun p : ℝ × ℝ => incoming (w p.1) p.2)) :=
    joint_profile (g := fun p : ℝ × ℝ => fun b => max (w p.1 (p.2-b)) 0)
      ((h.comp (f:=fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2-q.2)) (by fun_prop)).max
        continuous_const) _
  have h₂ : Continuous (Function.uncurry (fun p : ℝ × ℝ => outgoing (w p.1) p.2)) :=
    joint_profile (g := fun p : ℝ × ℝ => fun b => max (-w p.1 (p.2+b)) 0)
      ((h.comp (f:=fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.1.2+q.2)) (by fun_prop)).neg.max
        continuous_const) _
  apply Measurable.add
  · apply Measurable.lintegral_prod_right
    exact ((h.neg.max continuous_const).measurable.ennreal_ofReal).mul
      (measurable_D h₁.measurable)
  apply Measurable.lintegral_prod_right
  exact ((h.max continuous_const).measurable.ennreal_ofReal).mul
    (measurable_D h₂.measurable)

end DeGregorio.Ray

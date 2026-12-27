module
public import DeGregorio.ProductEnergy

/-! # Propagation of higher spatial derivatives for the projected flow -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

abbrev spaceJet (w : Field) (k : ℕ) : Field := fun s => iteratedDeriv k (w s)

theorem time_space {w : Field} (hw : Smooth w) (k : ℕ) :
    dt (spaceJet w k) = spaceJet (dt w) k := by
  induction k with
  | zero =>
    have e (v : Field) : spaceJet v 0 = v := funext fun _ => iteratedDeriv_zero
    rw [e,e]
  | succ k ih =>
    have e (v : Field) : spaceJet v (k+1) = dx (spaceJet v k) := by
      funext t
      exact iteratedDeriv_succ
    rw [e,e,← ih]
    exact funext (fun t => funext ((hw.jet k).mixed t))

theorem propagate {g : Field} (hg : Smooth g) {C T : ℝ} (hc : 0 ≤ C) (ht : 0 ≤ T)
    (he : ∀ t, |t| ≤ T → |rate (g t) (dt g t)| ≤ C*(1+mass (g t)))
    {t : ℝ} (h : |t| ≤ T) : mass (g t) ≤ (1+mass (g 0))*exp (C*T) := by
  let H := fun s => log (1+mass (g s))
  have d (s : ℝ) (hs : s ∈ Icc (-T) T) : ∃ d, HasDerivAt H d s ∧ ‖d‖ ≤ C := by
    have h₀ := add_pos_of_pos_of_nonneg one_pos (nonneg (g s))
    refine ⟨_,((mass_deriv hg s).const_add 1).log h₀.ne',?_⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos h₀,div_le_iff₀ h₀]
    exact he s (abs_le.mpr hs)
  have hh := (convex_Icc (-T) T).norm_image_sub_le_of_norm_deriv_le (f:=H)
    (C:=C) (fun s hs => by obtain ⟨_,e,_⟩ := d s hs; exact e.differentiableAt)
    (fun s hs => by obtain ⟨_,e,eb⟩ := d s hs; rwa [e.deriv])
    (x:=0) (by constructor <;> linarith) (abs_le.mp h)
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have hv : H t ≤ H 0 + C*T := by
    linarith only [(abs_le.mp hh).2,mul_le_mul_of_nonneg_left h hc]
  have e := exp_le_exp.mpr hv
  unfold H at e
  rw [exp_add,exp_log (add_pos_of_pos_of_nonneg one_pos (nonneg (g t))),
    exp_log (add_pos_of_pos_of_nonneg one_pos (nonneg (g 0)))] at e
  linarith only [e]

namespace Family
variable {N : ℕ} {w u : Field} {f : ℝ → ℝ} {B : ℝ} (h : Family w u N f B)
include h

theorem B_nonneg : 0 ≤ B := (square_nonneg f).trans h.size

theorem initial_jet (k : ℕ) : mass (iteratedDeriv k (w 0)) ≤ mass (iteratedDeriv k f) :=
  (h.initial.jet h.start (h.w_data 0) k).contract (by simp) (h.start.jet k).1.continuous
    ((h.w_data 0).jet k).1.continuous

theorem jet_rate (k : ℕ) {t : ℝ} (ht : |t| ≤ lifespan B) :
    rate (spaceJet w k t) (dt (spaceJet w k) t) =
      rate (iteratedDeriv k (w t)) (iteratedDeriv k (rhs (u t) (w t))) := by
  have hs := rhs_smooth (h.u_data t) (h.w_data t)
  have e := ((h.equation t ht).jet hs (h.dw_data t) k).rate_eq
    ((h.support t).jet (h.w_data t) k) (hs.jet k).1.continuous
      ((h.dw_data t).jet k).1.continuous ((h.w_data t).jet k).1.continuous
  rw [time_space h.hw]
  rw [one_mul] at e
  exact e

theorem base {t : ℝ} (ht : |t| ≤ lifespan B) : Lower (w t) 4 (2*(1+B)) := by
  have hn := h.bound t ht
  have h₃ := (le_add_of_nonneg_left (nonneg (w t))).trans hn
  intro j hj
  interval_cases j
  · rw [iteratedDeriv_zero]
    exact (le_add_of_nonneg_right (nonneg _)).trans hn
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact (lower_order (h.w_data t)).trans hn
  · simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    exact (poincare (h.w_data t).derivative.derivative
      (average_derivative (h.w_data t).derivative)).trans h₃
  · rw [third_eq]
    exact h₃

end Family
end DeGregorio.Galerkin

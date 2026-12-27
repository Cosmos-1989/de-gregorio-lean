module
public import DeGregorio.TransportBand
public import DeGregorio.Interior

/-!
# Identifying the interior and the two boundary fluxes

The velocity increment in the separation flux is the integral
of the full strain. Substitution produces twice its bracket.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace DeGregorio.Flux

def work (f u : ℝ → ℝ) (a b : ℝ) :=
  2 * (∫ r in a..b, inner f (deriv u) r) + boundary f u a - boundary f u b

theorem edge_integral {p n u : ℝ → ℝ} (hp : Continuous p) (hn : Continuous n)
    (hu : Continuous u) (r : ℝ) :
    edge p n u r = ∫ x in (0 : ℝ)..2*π, p x * n (x+r) * (u (x+r)-u x) := by
  rw [edge,row,row, ← intervalIntegral.integral_sub
    ((row_cont_in hp (hu.mul hn) r).intervalIntegrable _ _)
    ((row_cont_in (hu.mul hp) hn r).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Pi.mul_apply]
  ring

theorem bracket_velocity {u : ℝ → ℝ} (hu : SmoothDatum u) (x r : ℝ) :
    bracket (deriv u) x r = deriv u x + deriv u (x+r) - 2/r * (u (x+r)-u x) := by
  rw [bracket, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => ((contDiff_infty_iff_deriv.mp hu.1).1 y).hasDerivAt)
    (hu.derivative.1.continuous.intervalIntegrable _ _)]

def positivePart (v : ℝ → ℝ) := fun x => max (v x) 0
def negativePart (v : ℝ → ℝ) := fun x => max (-v x) 0
def liftRate (q p : ℝ → ℝ) := fun x => q x * (2*p x)

theorem edge_boundary {v u : ℝ → ℝ} (hv : Continuous v) (hu : Continuous u) (r : ℝ) :
    edge (positivePart v) (negativePart v) u r / r^4 = boundary v u r := by
  rw [edge_integral (p := positivePart v) (n := negativePart v) (hv.max continuous_const)
      (hv.neg.max continuous_const) hu,
      boundary, intervalIntegral.integral_div]
  rfl

theorem source_inner {v u : ℝ → ℝ} (hv : Continuous v) (hu : SmoothDatum u) (r : ℝ) :
    source (positivePart v) (negativePart v) (liftRate (deriv u) (positivePart v))
      (liftRate (deriv u) (negativePart v)) u r = 2 * inner v (deriv u) r := by
  have hp : Continuous (positivePart v) := hv.max continuous_const
  have hn : Continuous (negativePart v) := hv.neg.max continuous_const
  have hf {p : ℝ → ℝ} (hc : Continuous p) : Continuous (liftRate (deriv u) p) :=
    hu.derivative.1.continuous.mul (hc.const_mul 2)
  have hi := (row_cont_in (hf hp) hn r).intervalIntegrable (μ := volume) 0 (2*π)
  have hj := (row_cont_in hp (hf hn) r).intervalIntegrable (μ := volume) 0 (2*π)
  have hk : IntervalIntegrable (fun x => positivePart v x * negativePart v (x+r) *
      (u (x+r)-u x)) volume 0 (2*π) := ((row_cont_in hp hn r).mul ((hu.1.continuous.comp
    (continuous_id.add (continuous_const (y := r)))).sub hu.1.continuous)).intervalIntegrable
      (μ := volume) 0 (2*π)
  rw [source,row,row, ← intervalIntegral.integral_add hi hj, edge_integral hp hn hu.1.continuous,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi.add hj)
      (hk.const_mul _), ← intervalIntegral.integral_div, inner, periodMeasure,
    ← intervalIntegral.integral_of_le two_pi_pos.le, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [density, bracket_velocity hu, pair, liftRate, positivePart, negativePart]
  ring

theorem zero_fields (v u : Field) (t : ℝ) :
    softField v 0 t = positivePart (v t) ∧ softField (-v) 0 t = negativePart (v t) ∧
    softAdv v u 0 t = liftRate (dx u t) (positivePart (v t)) ∧
    softAdv (-v) u 0 t = liftRate (dx u t) (negativePart (v t)) := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext x <;> simp [softField, softAdv, soft_zero, loss_zero,
    positivePart, negativePart, liftRate]

theorem zero_band (v : Field) (t a b : ℝ) :
    band (softField v 0 t) (softField (-v) 0 t) a b =
      ∫ r in a..b, mass (v t) r / r^4 := by
  have hh := zero_fields v v t
  rw [hh.1, hh.2.1]
  rfl

theorem zero_net {v u : Field} (t : ℝ) (hv : Continuous (v t)) (hu : SmoothDatum (u t))
    (a b : ℝ) : softNet v u 0 t a b = work (v t) (u t) a b := by
  obtain ⟨hp,hn,hA,hD⟩ := zero_fields v u t
  rw [softNet, hp, hn, hA, hD, net, edge_boundary hv hu.1.continuous,
    edge_boundary hv hu.1.continuous, work, ← intervalIntegral.integral_const_mul]
  congr 2
  apply intervalIntegral.integral_congr
  exact fun r _ => source_inner hv hu r

namespace Transport
variable {v u : Field} {s t : ℝ} (h : Transport v u s t)
include h

theorem work_cont {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun τ => work (v τ) (u τ) a b) := by
  have he (τ : ℝ) := zero_net (v := v) (u := u) τ (h.scalar.space τ).continuous
    ⟨h.vel.space τ,h.uper τ⟩ a b
  have heq : (fun τ => softNet v u 0 τ a b) = (fun τ => work (v τ) (u τ) a b) := funext he
  rw [← heq]
  exact (h.continuous_net ha hab).comp (f := fun τ : ℝ => ((0 : ℝ),τ))
    (continuous_const.prodMk continuous_id)

theorem band_formula {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, mass (v t) r / r^4) - (∫ r in a..b, mass (v s) r / r^4) =
      ∫ τ in s..t, work (v τ) (u τ) a b := by
  rw [← zero_band v t, ← zero_band v s, h.change_at_zero ha hab]
  apply intervalIntegral.integral_congr
  intro τ _
  exact zero_net (v := v) (u := u) τ (h.scalar.space τ).continuous ⟨h.vel.space τ,h.uper τ⟩ a b

end Transport
end DeGregorio.Flux

module
public import DeGregorio.InteriorPrice
public import DeGregorio.TransportDissipation

/-! # A linear error in the retained interaction -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Line Flux


variable {w v u q : ℝ → ℝ} {K R : ℝ}

/-- All bounds in this structure are independent of higher derivatives
of the modified profile. -/
structure Accuracy (w v : ℝ → ℝ) (K R : ℝ) : Prop where
  constant : 1 ≤ K
  level : 1024 ≤ R
  small : ∀ r ∈ Ioc (0:ℝ) 1, mass v r ≤ K*R^2*r^3
  amplitude : ∀ x, |w x-v x| * L R ≤ K
  regular : Half (fun x => w x-v x) (K*R)

namespace Accuracy
variable (h : Accuracy w v K R)
include h

theorem interior_bound (hw : SmoothDatum w) (hv : SmoothDatum v)
    (hq : Continuous q) (hp : Function.Periodic q (2*π)) (hh : Hilbert (fun x => w x-v x) q)
    (hi : Integrable (Function.uncurry (density v q)) (periodMeasure.prod Ray.ray)) :
    |∫ x in (0:ℝ)..2*π, ∫ r in Ioi (0:ℝ), density v q x r| ≤
      640*K^2 + 160*K*ordered v (fineCut R) := by
  obtain ⟨_,t⟩ := test_of_smooth (g:=fun x => w x-v x) ⟨hw.1.sub hv.1,hw.2.sub hv.2⟩
  have k := fine_ok h.level
  have hk := zero_lt_one.trans_le h.constant
  have hs := uniform t (by linarith only [h.level] : 1 ≤ R)
    h.regular hk.le h.amplitude hq hp hh
  have hj : IntegrableOn (inner v q) (Ioi 0) := hi.integral_prod_right
  have ha : fineCut R ∈ Ioc (0:ℝ) 1 := ⟨k.pos,by linarith only [k.cap]⟩
  have hd := price_inner hv hq hj (mul_nonneg hk.le k.level) ha h.small
    (fun r hr => bracket_quarter t h.regular hq hp hh hr) hs
  rw [intervalIntegral.integral_of_le two_pi_pos.le,integral_integral_swap hi]
  change |Flux.interior v q 0| ≤ _
  linarith only [hd,mul_le_mul_of_nonneg_left (fine_quarter h.level) (sq_nonneg K)]

theorem rate_bound (hw : SmoothDatum w) (hv : SmoothDatum v) (hu : SmoothDatum u)
    (hh : Hilbert w (deriv u)) :
    rate v u + (Ray.dissipation v).toReal/2 ≤
      mainTerm v (deriv u) + 2000*K^2*(1+ordered v (fineCut R)) := by
  obtain ⟨hc,hp,he,hi,_,_,hd⟩ := error_estimate hv hu hw.1.continuous hh
  have hb := h.interior_bound hw hv hc hp he hi
  have h₁ : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (Ray.dissipation v).toReal from ENNReal.toReal_nonneg)
  have k := fine_ok h.level
  obtain ⟨_,p⟩ := profile_of_smooth hv
  have h₃ : 0 ≤ ordered v (fineCut R) := by
    rw [p.ordered_eq k.pos]
    exact integral_nonneg (fun _ => div_nonneg (mass_nonneg ..) (by positivity))
  have h₄ : 320*K ≤ 2000*K^2 := by nlinarith only [h.constant,sq_nonneg (K-1)]
  linarith only [hd,(abs_le.mp hb).2,h₂,sq_nonneg K,mul_le_mul_of_nonneg_right h₄ h₃]

end Accuracy
end DeGregorio.Material

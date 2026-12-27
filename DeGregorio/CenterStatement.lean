module
public import DeGregorio.CenterMass

/-! # Two bounds on absolute mass for any finite family of principal pieces -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff ENNReal
namespace DeGregorio.Pieces

theorem two_masses {ι : Type*} [Fintype ι] (u w : ℝ → ℝ) (x : ℝ)
    (cu : ContDiff ℝ ∞ u) (pu : Function.Periodic u (2*π))
    (cw : ContDiff ℝ ∞ w) (pw : Function.Periodic w (2*π))
    (hh : ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
        (fun y => ((deriv u y : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun y => (w y : ℂ)) n)
    {R U ε y : ℝ} (hr : 0 < R) (hb : ∀ s, |w s| ≤ |s-x| * R)
    (he : |ε| = 1) (hy : 0 < y) (hu : 0 ≤ U) (a b : ι → ℝ) :
    let m := (AddCircle.fourierCoeffOn two_pi_pos (fun s => (w s : ℂ)) 0).re
    let T := fun k : ℕ => ∑' n : ℕ, if k < n then
      AddCircle.fourierCoeffOn two_pi_pos (fun s => (u s : ℂ)) n *
        AddCircle.fourier n (x : AddCircle (2*π)) else 0
    let P := ∑' k : ℕ, 2*(2*(k:ℝ)+1)*‖T k‖^2
    let f := fun r => ε*w (x+ε*r)
    let D := Ray.D (Ray.profile (3/2) f)
    let N : ℝ := Fintype.card ι
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ y ∧
      ((∀ t ∈ Ioo (a i) (b i), 0 ≤ f t) ∨ (∀ t ∈ Ioo (a i) (b i), f t ≤ 0))) →
    (∀ t ∈ Ioo 0 y, |f t| ≤ U ∨ ∃ i, t ∈ Ioo (a i) (b i)) →
    D ≠ ⊤ ∧
    (∫ t in (0:ℝ)..y, |f t|) ≤ min
      ((√(U*R) + 2*N*(4 + 3*exp 1*(1+2*log (1+R*√y))*√D.toReal)) * (y*√y))
      ((U + 2*N*(|m| + 2 + √(2*P*(1+2*log (1+2*R))))) * y) := by
  intro m T P f D N ha hc
  have c : Cover f y U a b := ⟨hy,hu,ha,hc⟩
  have wu : SmoothDatum u := ⟨cu,pu⟩
  have ww : SmoothDatum w := ⟨cw,pw⟩
  have hp : P = Pressure.P u x := (Trace.pressure_sum wu x).tsum_eq
  have hf : Continuous f := by
    have h := cw.continuous
    unfold f
    fun_prop
  have heq (t : ℝ) : |f t| = |w (x+ε*t)| := by unfold f; rw [abs_mul,he,one_mul]
  obtain ⟨Q,hq⟩ := Flux.test_of_smooth ww
  have hs (t : ℝ) : |f t| ≤ Q := (heq t).trans_le (hq.bound _)
  have hl (r : ℝ) (hr' : 0 ≤ r) : |f r| ≤ R*r := by
    refine (heq r).trans_le ((hb _).trans_eq ?_)
    rw [add_sub_cancel_left,abs_mul,he,one_mul,abs_of_nonneg hr',mul_comm]
  rw [hp]
  refine ⟨(Window.primitive_growth f hf hs hr.le hl hy).1,le_min
    (c.absolute_growth hf hs hr.le hl) ?_⟩
  simp_rw [heq]
  exact c.pressure_mass wu ww hh hr hb he

end DeGregorio.Pieces

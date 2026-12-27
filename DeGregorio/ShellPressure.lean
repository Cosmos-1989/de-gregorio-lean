module
public import DeGregorio.ShellComparison

/-! # One sign cover at unit scale suffices for all smaller radii -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Pieces

theorem Cover.restrict {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {U T t : ℝ} {a b : ι → ℝ}
    (h : Cover f T U a b) (ht : t ∈ Ioc (0:ℝ) T) :
    Cover f t U (fun i => min (a i) t) (fun i => min (b i) t) := by
  refine ⟨ht.1,h.size,fun i => ?_,fun r hr => ?_⟩
  · obtain ⟨ha,hab,_,hh⟩ := h.sign i
    refine ⟨le_min ha ht.1.le,min_le_min_right t hab,min_le_right _ _,?_⟩
    have he : Ioo (min (a i) t) (min (b i) t) ⊆ Ioo (a i) (b i) := by
      intro v hv
      simp only [mem_Ioo,min_lt_iff,lt_min_iff] at hv
      exact ⟨hv.1.resolve_right hv.2.2.not_gt,hv.2.1⟩
    exact hh.imp (fun hx v hv => hx v (he hv)) (fun hx v hv => hx v (he hv))
  rcases h.bound r ⟨hr.1,hr.2.trans_le ht.2⟩ with hs|⟨i,hi⟩
  · exact .inl hs
  exact .inr ⟨i,lt_of_le_of_lt (min_le_left _ _) hi.1,lt_min hi.2 hr.2⟩

end DeGregorio.Pieces

namespace DeGregorio.Shell

def factor (m R : ℝ) := |m| + 2 + √(2*(1+2*log (1+2*R)))

theorem pressure_nn {u : ℝ → ℝ} (hu : SmoothDatum u) (z : ℝ) : 0 ≤ Pressure.P u z := by
  rw [← (Trace.pressure_sum hu z).tsum_eq]
  exact tsum_nonneg (fun k => by positivity)

theorem pressure_factor {u w : ℝ → ℝ} {R : ℝ} (hu : SmoothDatum u) (hr : 0 < R) (z : ℝ) :
    Pieces.pressureFactor u w z R ≤ factor (coeff w 0).re R * √(1+Pressure.P u z) := by
  have hp := pressure_nn hu z
  have hl := log_nonneg (show 1 ≤ 1+2*R by linarith)
  have he := Real.sqrt_le_sqrt (le_add_of_nonneg_left (a:=Pressure.P u z) zero_le_one)
  have ht : 1 ≤ √(1+Pressure.P u z) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right hp)
  unfold Pieces.pressureFactor factor
  rw [show 2*Pressure.P u z*(1+2*log (1+2*R)) =
    2*(1+2*log (1+2*R))*Pressure.P u z by ring,Real.sqrt_mul (by positivity),add_mul]
  exact add_le_add (le_mul_of_one_le_right (by positivity) ht)
    (mul_le_mul_of_nonneg_left he (sqrt_nonneg _))

theorem arm_pressure {ι : Type*} [Fintype ι] {w u : ℝ → ℝ} {z ε R U t K : ℝ}
    {a b : ι → ℝ} (hw : SmoothDatum w) (hu : SmoothDatum u) (hh : Hilbert w (deriv u))
    (hr : 0 < R) (hb : ∀ x, |w x| ≤ |x-z| * R) (he : |ε| = 1)
    (hc : Pieces.Cover (fun r => ε*w (z+ε*r)) 1 U a b)
    (hk : U + 2*Fintype.card ι*factor (coeff w 0).re R ≤ K) (ht : t ∈ Ioc (0:ℝ) 1) :
    size (arm w z ε) t ≤ K*√(1+Pressure.P u z)*t := by
  refine ((hc.restrict ht).pressure_mass hu hw hh hr hb he).trans
    (mul_le_mul_of_nonneg_right ?_ ht.1.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (sqrt_nonneg _))
  rw [add_mul,mul_assoc (2*_) (factor _ _)]
  exact add_le_add (le_mul_of_one_le_right hc.size
    (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (pressure_nn hu z))))
    (mul_le_mul_of_nonneg_left (pressure_factor hu hr z) (by positivity))

end DeGregorio.Shell

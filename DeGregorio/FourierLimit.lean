module
public import DeGregorio.SmoothLimit

/-! # Fourier coefficients commute with the smooth limit -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

theorem coefficient_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℤ)
    {δ : ℝ} (h : ∀ x ∈ Icc 0 (2*π), dist (f x) (g x) ≤ δ) :
    dist (coeff f k) (coeff g k) ≤ δ := by
  rw [dist_eq_norm,← coeff_sub hf hg]
  refine (norm_bound _ _).trans ?_
  have e : (∫ x in (0:ℝ)..2*π, |f x - g x|) ≤ ∫ _ in (0:ℝ)..2*π, δ :=
    intervalIntegral.integral_mono_on two_pi_pos.le
      ((hf.sub hg).abs.intervalIntegrable _ _) intervalIntegrable_const
      (fun x hx => by simpa only [Real.dist_eq] using h x hx)
  refine (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 1/(2*π))).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hπ := pi_pos
  exact le_of_eq (by field_simp)

theorem AllJets.coeff_limit {B t : ℝ} {f : SeqField} (h : AllJets (domain B) f)
    (ht : t ∈ domain B) (k : ℤ) :
    Tendsto (fun n => coeff (f n t) k) along (𝓝 (coeff (limit f t) k)) := by
  have e : TendstoUniformlyOn (fun n x => f n t x) (limit f t) along (Icc 0 (2*π)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      (h.uniform.comp (fun x => (t,x)) (fun _ _ => ⟨ht,mem_univ _⟩)
        (continuous_const.prodMk continuous_id).continuousOn)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp e (ε/2) (by positivity)] with n hn
  rw [dist_comm]
  exact (coefficient_bound (h.smooth_slice ht).1.continuous
    (h.reg.data n t).1.continuous k (fun x hx => (hn x hx).le)).trans_lt (by linarith)

theorem eventually_mem (k : ℤ) : ∀ᶠ n in along, k ∈ band n := by
  apply along_le
  filter_upwards [eventually_ge_atTop k.natAbs] with n hn
  rw [in_band]
  omega

theorem nonlinear_limit {B t : ℝ} {f g : SeqField}
    (hf : AllJets (domain B) f) (hg : AllJets (domain B) g) (ht : t ∈ domain B) :
    limit (nonlinear f g) t = rhs (limit g t) (limit f t) := by
  funext x
  have e := ((hg.X.value ht x).mul (hf.value ht x)).sub
    ((hg.value ht x).mul (hf.X.value ht x))
  have hv : limit (nonlinear f g) t x =
      limit (X g) t x * limit f t x - limit g t x * limit (X f) t x :=
    tendsto_nhds_unique ((hf.nonlinear hg).value ht x) e
  rw [hv,← hf.dx_limit ht,← hg.dx_limit ht]
  rfl

end DeGregorio.Galerkin

module
public import DeGregorio.BandFormula
public import DeGregorio.FarTail

/-!
# Uniform removal of the two cutoffs

One constant on the compact time strip controls the two profiles,
the full strain, and its Lipschitz modulus. The rate may depend on
this constant. The limiting identity does not.
-/

@[expose] public section
noncomputable section
open Set Real MeasureTheory Filter Topology
open scoped ContDiff
namespace DeGregorio.Flux

structure Envelope (f u : ℝ → ℝ) (K : ℝ) : Prop where
  scalar : Profile f K
  vel : Profile u K
  strain : Test (deriv u) K
  f_bound : ∀ x, |f x| ≤ K
  u_bound : ∀ x, |u x| ≤ K

def rate (f u : ℝ → ℝ) := 2 * interior f (deriv u) 0 + mainTerm f (deriv u)

def workError (K a : ℝ) :=
  2 * (farCost K K * (a^3/3) + nearCost K K * (2 * √a)) +
  (K*massCost K + fluxCost K K)*a + ((K+K) * (K^2 * (2*π))) * a^4

def renorm (f : ℝ → ℝ) (a : ℝ) :=
  (∫ r in a..a⁻¹, mass f r / r^4) - logCoeff f * log (1/a)

theorem workError_limit (K : ℝ) : Tendsto (workError K) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (workError K) := by unfold workError; fun_prop
  have he : workError K 0 = 0 := by simp [workError]
  simpa only [he] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto

theorem Envelope.work_bound {f u : ℝ → ℝ} {K a : ℝ} (h : Envelope f u K)
    (ha : a ∈ Ioc (0 : ℝ) 1) : |work f u a a⁻¹ - rate f u| ≤ workError K a := by
  have hi := (abs_sub_le (∫ r in a..a⁻¹, inner f (deriv u) r) (interior f (deriv u) a)
    (interior f (deriv u) 0)).trans (add_le_add
      (interior_far h.scalar h.strain.half h.f_bound ha)
      (h.scalar.interior_estimate h.strain.half ha))
  have hn := h.scalar.boundary_control h.vel h.strain ha
  have hf := boundary_far h.scalar.diff.continuous h.vel.diff.continuous h.f_bound h.u_bound a
  unfold work rate workError
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
    (abs_le.mp hn).1,(abs_le.mp hn).2,(abs_le.mp hf).1,(abs_le.mp hf).2]

theorem Profile.renorm_limit {f : ℝ → ℝ} {B : ℝ} (h : Profile f B) :
    Tendsto (renorm f) (𝓝[>] (0 : ℝ)) (𝓝 (energy f)) := by
  let C := (supNorm f)^2 * (2*π)
  have ht : Tendsto (fun a : ℝ => C*(a^3/3)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun a : ℝ => C*(a^3/3)) := by fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hm : Tendsto (fun a => (∫ r in a..a⁻¹, mass f r / r^4) - ordered f a)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with a ha
    rw [norm_eq_abs]
    exact mass_far h (supNorm_bound h.diff.continuous h.periodic) ha
  have he := hm.add h.energy_limit
  rw [zero_add] at he
  apply he.congr'
  exact Eventually.of_forall fun a => by unfold renorm; ring

theorem strip_sup {v : Field} (hv : Smooth v) (pv : Periodic v) (s t : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ uIcc s t, ∀ x, |v τ x| ≤ K := by
  obtain ⟨C,hC⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn
    (continuous_supNorm hv).continuousOn
  refine ⟨max 0 C, le_max_left _ _, fun τ hτ x => ?_⟩
  have hh := hC τ hτ
  rw [norm_eq_abs] at hh
  exact (supNorm_bound (hv.space τ).continuous (pv τ) x).trans
    ((le_abs_self _).trans (hh.trans (le_max_right _ _)))

theorem Transport.envelope {v u : Field} {s t : ℝ} (h : Transport v u s t) :
    ∃ K : ℝ, ∀ τ ∈ uIcc s t, Envelope (v τ) (u τ) K := by
  obtain ⟨A,ha,hA⟩ := strip_sup h.scalar h.per s t
  obtain ⟨B,hb,hB⟩ := strip_sup h.scalar.space_smooth.space_smooth h.per.space.space s t
  obtain ⟨C,hc,hC⟩ := strip_sup h.vel h.uper s t
  obtain ⟨D,hd,hD⟩ := strip_sup h.vel.space_smooth h.uper.space s t
  obtain ⟨E,he,hE⟩ := strip_sup h.vel.space_smooth.space_smooth h.uper.space.space s t
  let K := 1+A+B+C+D+E
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,fun τ hτ => ?_⟩
  have hv : SmoothDatum (v τ) := ⟨h.scalar.space τ,h.per τ⟩
  have hu : SmoothDatum (u τ) := ⟨h.vel.space τ,h.uper τ⟩
  have lip : Lip (deriv (u τ)) K :=
    lip_of_deriv (contDiff_infty_iff_deriv.mp hu.derivative.1).1 (fun x =>
      (hE τ hτ x).trans (by unfold K; linarith))
  exact ⟨⟨(contDiff_infty_iff_deriv.mp hv.1).1,hv.2,hk,
    lip_of_deriv (contDiff_infty_iff_deriv.mp hv.derivative.1).1
      (fun x => (hB τ hτ x).trans (by unfold K; linarith))⟩,
    ⟨(contDiff_infty_iff_deriv.mp hu.1).1,hu.2,hk,lip⟩,
    ⟨hu.derivative.1.continuous,hu.derivative.2,hk.le,
      fun x => (hD τ hτ x).trans (by unfold K; linarith),lip⟩,
    fun x => (hA τ hτ x).trans (by unfold K; linarith),
    fun x => (hC τ hτ x).trans (by unfold K; linarith)⟩

end DeGregorio.Flux

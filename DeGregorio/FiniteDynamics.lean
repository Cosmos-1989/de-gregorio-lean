module
public import DeGregorio.ModeSystem

/-! # Closing the real finite-dimensional equations -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

/-- Orthogonal projection of the Fourier coefficients, times a real scalar. -/
def Projects (N : ℕ) (c : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ n : ℤ, coeff g n = if n ∈ band N then c • coeff f n else 0

def Supported (N : ℕ) (g : ℝ → ℝ) : Prop := ∀ n ∉ band N, coeff g n = 0

variable {N : ℕ}

theorem sample_bound (f : ℝ → ℝ) (hf : Continuous f) (N : ℕ) :
    ‖sample N f‖ ≤ 1+square f := by
  have hn := square_nonneg f
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1+square f)).mpr
  intro n
  have h := le_hasSum (parseval hf) (n:ℤ) (fun _ _ => sq_nonneg _)
  have h₁ : (2*π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
  have h₂ : mass f ≤ square f := le_add_of_nonneg_right (nonneg _)
  unfold sample
  nlinarith only [h,mul_le_of_le_one_left (nonneg f) h₁,h₂,sq_nonneg (‖coeff f n‖-1)]

theorem sample_eq {a : ℝ → Modes N} {e : ℝ → ℝ} {f : ℝ → ℝ}
    (h₀ : a 0 = sample N f)
    (h : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt a (e t • system (a t)) t)
    {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    sample N (polynomial (a t)) = a t := by
  funext n
  change coeff (polynomial (a t)) n = a t n
  have eq : read (a t) (-↑n) = conj (read (a t) n) := reality h₀ h n n.property ht
  rw [spectrum,symm,eq, starRingEnd_self_apply]
  have hr : read (a t) n = a t n := by simp [read,n.property]
  rw [hr]
  ring

theorem projected_derivative {a : ℝ → Modes N} {e : ℝ → ℝ} {f : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (h₀ : a 0 = sample N f)
    (h : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt a (e t • system (a t)) t)
    {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    Projects N (e t) (force (a t)) (dt (fun s => polynomial (a s)) t) := by
  intro n
  have d := (curve ha).coeff_time n t
  by_cases hn : n ∈ band N
  · rw [ite_eq_left hn]
    have da := hasDerivAt_pi.mp (h t ht) ⟨n,hn⟩
    apply d.unique
    apply da.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrFun (sample_eq h₀ h hs) ⟨n,hn⟩
  · rw [ite_eq_right hn]
    apply d.unique
    apply (hasDerivAt_const t (0:ℂ)).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => (spectrum _ _).trans (symm_out _ hn)

structure Approx (w u : Field) (N : ℕ) (f : ℝ → ℝ) (R : ℝ) : Prop where
  hw : Smooth w
  hu : Smooth u
  pw : Periodic w
  pu : Periodic u
  initial : Projects N 1 f (w 0)
  support : ∀ t, Supported N (w t)
  strain : ∀ t, Hilbert (w t) (deriv (u t))
  gauge : ∀ t, (∫ r in (0:ℝ)..2*π, u t r) = 0
  ode : ∀ t ∈ Ioo (-1:ℝ) 1, ∃ c : ℝ, |c| ≤ 1 ∧ (square (w t) ≤ R → c = 1) ∧
    Projects N c (rhs (u t) (w t)) (dt w t)

theorem approximation (f : ℝ → ℝ) (N : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ w u, Approx w u N f R := by
  obtain ⟨a,e,ha,h₀,h⟩ := capped (smooth_system N) (sample N f)
    (show 0 < 1+R by positivity)
  have d := fun t (ht : t ∈ Ioo (-1:ℝ) 1) => (h t (Ioo_subset_Icc_self ht)).1
  refine ⟨fun t => polynomial (a t),fun t => velocity (a t),curve ha,velocity_curve ha,
    fun t => (data (a t)).2, fun t => (data (inverse (a t))).2, ?_,
    fun t n hn => (spectrum _ _).trans (symm_out _ hn),
    fun t => relation (a t),fun t => normalized (a t),?_⟩
  · intro n
    rw [h₀,spectrum,symm_sample,one_smul]
  intro t ht
  have he := (h t (Ioo_subset_Icc_self ht)).2
  refine ⟨e t,he.1,fun hb => he.2 ?_,projected_derivative ha h₀ d ht⟩
  have hb' := sample_bound _ (data (a t)).1.continuous N
  rw [sample_eq h₀ d ht] at hb'
  exact hb'.trans (by gcongr)

end DeGregorio.Galerkin

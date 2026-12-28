module
public import DeGregorio.TimeStability
public import DeGregorio.Strip

/-!
# Uniqueness and the remaining existence problem

On the segment between zero and any time the two smooth solutions coincide
whenever they agree at time zero. The estimate also gives equality of
the velocities, using the normalization on their means.
-/

@[expose] public section
open Real Set MeasureTheory Filter
open scoped ContDiff
namespace DeGregorio
namespace Energy

theorem unique_at {w u v r : Field} (T : ℝ)
    (h : ∀ t ∈ uIcc 0 T, EvolvesAt w u t)
    (h' : ∀ t ∈ uIcc 0 T, EvolvesAt v r t)
    (hu : ∀ t ∈ uIcc 0 T, (∫ x in (0 : ℝ)..(2 * π), u t x) = 0)
    (hr : ∀ t ∈ uIcc 0 T, (∫ x in (0 : ℝ)..(2 * π), r t x) = 0)
    (h₀ : w 0 = v 0) :
    w T = v T ∧ u T = r T := by
  have ht : T ∈ uIcc 0 T := right_mem_uIcc
  have hsub : uIcc 0 T ⊆ Icc (-|T|) |T| := uIcc_subset_Icc
    ⟨neg_nonpos.mpr (abs_nonneg T),abs_nonneg T⟩ ⟨neg_abs_le T, le_abs_self T⟩
  have a := h T ht
  have b := h' T ht
  obtain ⟨C₁,h₁⟩ := rectangle_bound a.hu.space_smooth T
  obtain ⟨C₂,h₂⟩ := rectangle_bound b.hw T
  obtain ⟨C₃,h₃⟩ := rectangle_bound b.hw.space_smooth T
  let M := max C₁ (max C₂ C₃)
  have hd : mass (diff w v T) = 0 := by
    apply zero_initial (C := 7 * M) (E := fun s => mass (diff w v s)) _
      (fun t => nonneg _) (fun t hT =>
        difference_rate (h t hT) (h' t hT) (hu t hT) (hr t hT)
          (fun x hx => (h₁ t (hsub hT) x hx).trans (le_max_left _ _))
          (fun x hx => (h₂ t (hsub hT) x hx).trans ((le_max_left _ _).trans (le_max_right _ _)))
          (fun x hx => (h₃ t (hsub hT) x hx).trans ((le_max_right _ _).trans (le_max_right _ _))))
    simp [mass, diff, h₀]
  have hw : SmoothDatum (diff w v T) := a.w_data.sub b.w_data
  have hv : SmoothDatum (diff u r T) := a.u_data.sub b.u_data
  have ha := poincare hv (diff_normalized a b (hu T ht) (hr T ht))
  have hb := hilbert hw.1.continuous hv.derivative.1.continuous (diff_hilbert a b)
  have hz := le_antisymm ((ha.trans hb).trans hd.le) (nonneg _)
  exact ⟨funext (fun x => sub_eq_zero.mp (mass_zero hw hd x)),
    funext (fun x => sub_eq_zero.mp (mass_zero hv hz x))⟩

end Energy

theorem Solution.unique {w₀ : ℝ → ℝ} {w u v r : Field}
    (h : Solution w₀ w u) (h' : Solution w₀ v r) : w = v ∧ u = r := by
  have he (T : ℝ) := Energy.unique_at T (fun t _ => h.evolvesAt t)
    (fun t _ => h'.evolvesAt t) (fun t _ => h.normalized t)
    (fun t _ => h'.normalized t) (h.initial.trans h'.initial.symm)
  exact ⟨funext (fun t => (he t).1), funext (fun t => (he t).2)⟩

/-- Uniqueness for the full normalized periodic PDE on any closed segment
joining time zero to T, including negative T. -/
theorem uniqueness (T : ℝ) (w u v r : ℝ → ℝ → ℝ) :
    let solves := fun (f g : ℝ → ℝ → ℝ) =>
      ContDiff ℝ ∞ (Function.uncurry f) ∧ ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ t, Function.Periodic (f t) (2 * π)) ∧ (∀ t, Function.Periodic (g t) (2 * π)) ∧
      ∀ t ∈ uIcc 0 T, (∫ x in (0 : ℝ)..(2 * π), g t x) = 0 ∧
        (∀ᶠ s in nhds t, ∀ n : ℤ,
          AddCircle.fourierCoeffOn two_pi_pos (fun y => ((deriv (g s) y : ℝ) : ℂ)) n =
          (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
            AddCircle.fourierCoeffOn two_pi_pos (fun y => (f s y : ℂ)) n) ∧
        ∀ x, deriv (fun s => f s x) t + g t x * deriv (f t) x = deriv (g t) x * f t x
    solves w u → solves v r → w 0 = v 0 → w T = v T ∧ u T = r T := by
  intro _ h k e
  refine Energy.unique_at T (fun t ht => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_⟩)
    (fun t ht => ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,?_,?_⟩)
    (fun t ht => (h.2.2.2.2 t ht).1) (fun t ht => (k.2.2.2.2 t ht).1) e
  · exact (h.2.2.2.2 t ht).2.1
  · exact (h.2.2.2.2 t ht).2.2
  · exact (k.2.2.2.2 t ht).2.1
  · exact (k.2.2.2.2 t ht).2.2

/-- Existence alone suffices, since uniqueness and the strip estimates follow. -/
def GlobalExistence : Prop :=
  ∀ w₀ : ℝ → ℝ, SmoothDatum w₀ → ∃ w u : Field, Solution w₀ w u

theorem regularity_iff_existence : GlobalRegularity ↔ GlobalExistence := by
  constructor
  · intro h w₀ hw
    obtain ⟨w,u,hs,_⟩ := h w₀ hw
    exact ⟨w,u,hs⟩
  · intro h w₀ hw
    obtain ⟨w,u,hs⟩ := h w₀ hw
    exact ⟨w,u,hs,fun _ _ hp => hp.unique hs, fun T _ => strip_bound hs.vorticity hs.velocity T⟩

end DeGregorio

module
public import DeGregorio.FlowMaximum

/-! # The running maximum and the material formula for the finite part -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff Classical
namespace DeGregorio.Fisher

theorem uniform_budget (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    (h₀ : ∀ x, X 0 x = x) (hc : w 0 c = 0)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    {K₀ K₁ : ℝ} (hk : exp 1 ≤ K₀)
    (ht : coefficient (w 0) c (sSup ((fun x => |deriv (w 0) x|) '' Icc 0 (2*π))) ≤ K₁) :
    let Y := fun t => level (w t) (X t c) K₀ K₁
    let R := fun t => max (exp 1) (sSup (Y '' Icc 0 t))
    ContinuousOn Y (Icc 0 T) ∧ ContinuousOn R (Icc 0 T) ∧ MonotoneOn R (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, chargeSum (w t) (X t c) = chargeSum (w 0) c ∧
      (∀ z, w t z = 0 → |deriv (u t) z| ≤ 48*R T ∧
        (∀ x, |w t x| ≤ |x-z| * R T) ∧
        ∀ x, 0 < |x-z| → |x-z| ≤ 1/4 →
          |deriv (u t) x-deriv (u t) z| ≤ 256*R T*|x-z| * (1+|log (|x-z|)|)) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  have hm := h.running_regularity hc hk K₁
  exact ⟨h.current_cont hc hk K₁,hm.1,hm.2,fun t hs =>
    ⟨(h.shrink hs).conserved_charge c,(h.strain_until hc hk ht t hs).2⟩⟩

theorem material_fisher (w u X : ℝ → ℝ → ℝ) {T c : ℝ} (hT : 0 ≤ T)
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hx : ContDiff ℝ ∞ (Function.uncurry X))
    (pw : ∀ t, Function.Periodic (w t) (2*π)) (pu : ∀ t, Function.Periodic (u t) (2*π))
    (h₀ : ∀ x, X 0 x = x) (hc : w 0 c = 0)
    (he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n) :
    let F := fun t => information (w t) (X t c)
    let D := fun t => -2 * (∫ x in (0:ℝ)..2*π, |w t x| * deriv (deriv (deriv (u t))) x) +
      2*(∑' x : ℝ, (if x ∈ Ico (X t c) (X t c+2*π) ∧ w t x = 0
        then |deriv (w t) x| else 0) * deriv (u t) x)
    ContinuousOn F (Icc 0 T) ∧ ContinuousOn D (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt F (D t) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt F (D t) t) := by
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  intro F D
  have hd : D = (fun t => rate (w t) (dx u t) (X t c)) := by
    funext t
    dsimp only [D,rate,source,rootSum,dx]
    congr 2
    apply tsum_congr
    intro x
    unfold weight
    split <;> simp
  rw [hd]
  exact ⟨h.total_cont hc,h.rate_cont c,fun _ ht => h.fisher_derivWithin hc ht,
    fun _ ht => h.fisher_deriv hc ht⟩

end DeGregorio.Fisher

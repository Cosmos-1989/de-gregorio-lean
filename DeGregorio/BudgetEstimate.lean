module
public import DeGregorio.FisherLevel

/-! # The norm and modulus estimates of Lemma 6.1 -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ContDiff
namespace DeGregorio.Fisher

theorem level_data {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) :
    LevelBounds f c S K₀ K₁ :=
  ⟨⟨⟨hf,hp⟩,norm_profile ⟨hf,hp⟩,hc,hs⟩,hk,ht⟩

theorem fisher_budget {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) :
    let Y := level f c K₀ K₁
    let W := sSup ((fun x => |f x|) '' Icc 0 (2*π))
    mass f + log (K₀+norm3 f) ≤ Y ∧
    W ≤ variation f 0 (2*π) ∧
    variation f 0 (2*π) ≤ √(mass f * Y) + 4*π*S ∧
    energy f 0 (2*π) ≤ W * Y + 8*π*S^2 ∧
    ∀ z, f z = 0 → (∀ x, |f x| ≤ |x-z| * Y) ∧
      ∀ l r, z ∈ Icc l r → r-l ≤ 2*π → energy f l r ≤ (r-l)*Y^2 := by
  intro Y W
  have h := level_data hf hp hc hs hk ht
  have hm := h.data
  have he := h.funds
  have hi := hm.S_nonneg
  have hl : 1 + budget f (curvature f) c ≤ Y := by unfold Y; linarith only [he,hi]
  refine ⟨h.mass_log,hm.sup_le_variation,hm.variation_period.trans ?_,
    hm.square_period.trans ?_,?_⟩
  · exact add_le_add (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl (mass_pos f).le)) le_rfl
  · exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hl])
      (sup_nonneg hm.smooth)) le_rfl
  intro z hz
  refine ⟨fun x => (hm.linear hz x).1.trans
    (mul_le_mul_of_nonneg_left h.available (abs_nonneg _)),?_⟩
  intro l r hx hd
  exact (hm.local_energy hx hz hd).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg hm.nonneg (by positivity)) h.available 2)
    (sub_nonneg.mpr (hx.1.trans hx.2)))

theorem strain_budget {f q : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁)
    (hq : Continuous q) (hpq : Function.Periodic q (2*π)) (hh : ∀ k : ℤ,
      AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
        (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (f x : ℂ)) k)
    {R : ℝ} (hr : level f c K₀ K₁ ≤ R) :
    let W := sSup ((fun x => |f x|) '' Icc 0 (2*π))
    (∀ x, |q x| ≤ 36*(1+W)*(1+log R)) ∧
    ∀ z, f z = 0 → |q z| ≤ 48*R ∧
      ∀ x, 0 < |x-z| → |x-z| ≤ 1/4 →
        |q x-q z| ≤ 256*R*|x-z| * (1+|log (|x-z|)|) := by
  intro W
  have h := level_data hf hp hc hs hk ht
  have he := h.available.trans hr
  refine ⟨h.data.strain_bound hq hpq hh (h.one.trans hr) he,?_⟩
  intro z hz
  refine ⟨(h.data.strain_zero hq hpq hh hz).trans (mul_le_mul_of_nonneg_left he (by norm_num)),?_⟩
  intro x hx hu
  exact (h.data.strain_modulus hq hpq hh hz rfl hx hu).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) hx.le) (by positivity))

end DeGregorio.Fisher

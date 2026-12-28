module
public import DeGregorio.StrainBounds

/-! # Time moments of strain and pressure on a zero trajectory -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


open scoped ContDiff

theorem growing_strain (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (z U : ℝ) (hz : f z = 0)
    (hi : ∀ᶠ y in 𝓝 z, f y = 0 → y = z) :
    ∃ A B : ℝ, 1024 ≤ A ∧ 1 ≤ B ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
    (_hw : ContDiff ℝ ∞ (Function.uncurry w)) (_hu : ContDiff ℝ ∞ (Function.uncurry u))
    (_hx : ContDiff ℝ ∞ (Function.uncurry X))
    (_pw : ∀ t, Function.Periodic (w t) (2*π)) (_pu : ∀ t, Function.Periodic (u t) (2*π))
    (_h₀ : ∀ x, X 0 x = x)
    (_he : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun s => w s x) t + u t x * deriv (w t) x =
      deriv (u t) x * w t x)
    (_ho : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ x, deriv (fun r => X r x) s = u s (X s x))
    (_hh : ∀ t ∈ Icc 0 T, ∀ᶠ s in 𝓝 t, ∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((deriv (u s) x : ℝ) : ℂ)) n =
      (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w s x : ℂ)) n)
    (_hi : w 0 = f) (_hU : ∀ y, w 0 y = 0 → |deriv (u 0) y| ≤ U)
    (m R : ℝ) (_hm : (AddCircle.fourierCoeffOn two_pi_pos
      (fun x => ((w 0 x : ℝ) : ℂ)) 0).re = m)
    (_ht : T ≤ 1/(100*(1+m^2))) (_hs : 100*(10*(1+|m|))*T ≤ 1)
    (_ha : ∀ t ∈ Icc 0 T, 1 ≤ deriv (u t) (X t z))
    (K₀ K₁ : ℝ) (_hk : exp 1 ≤ K₀)
    (_hc : Fisher.coefficient f z (sSup ((fun x => |deriv f x|) '' Icc 0 (2*π))) ≤ K₁)
    (_hr : A ≤ R) (_he : R = max (exp 1)
      (sSup ((fun t => Fisher.level (w t) (X t z) K₀ K₁) '' Icc 0 T))),
    let q := fun t => deriv (u t) (X t z)
    let C := B*(1+log R)^12
    (∫ t in (0:ℝ)..T, √(q t^7)) ≤ C*R^(7/5:ℝ) ∧
    (∫ t in (0:ℝ)..T, q t) ≤ C*R^(2/5:ℝ) ∧
    (∫ t in (0:ℝ)..T, q t^2) ≤ C*R^(4/5:ℝ) ∧
    ∃ P : ℝ → ℝ, ContinuousOn P (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ P t ∧ HasDerivAt q ((q t^2+m^2)/2-P t) t) ∧
      (∫ t in (0:ℝ)..T, 1+P t) ≤ 2*C*R^(4/5:ℝ) ∧
      (∫ t in (0:ℝ)..T, (1+P t)/q t) ≤ 2*C*R^(2/5:ℝ) ∧
      (∫ t in (0:ℝ)..T, (1+P t)/q t^2) ≤ 1+(2+m^2)*T := by
  obtain ⟨p⟩ := plan ⟨hf,pf⟩ U
  obtain ⟨d⟩ := seed p ⟨hf,pf⟩ (show IsolatedZero f z from ⟨hz,hi⟩)
  let A := max d.threshold (4*Fisher.chargeSum f z)
  have hA : 1024 ≤ A := (d.scale (le_max_left _ _)).big
  refine ⟨A,d.allowance,hA,d.allowance_one,?_⟩
  intro w u X T hT hw hu hx pw pu h₀ he ho hh hif hU m R hm ht hs ha K₀ K₁ hk hc hr heq
  subst f
  change Fourier.mean (w 0) = m at hm
  subst m
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  obtain ⟨g,e⟩ := active_level h ⟨ht,hs⟩ hz hk hc hU ha heq (hA.trans hr)
    ((le_max_right _ _).trans hr)
  have hd : d.threshold ≤ R := (le_max_left _ _).trans hr
  have ha' := d.paid hd g e
  have hh' := StrainTime.from_flow h hz ha
  have hr' : 1 ≤ R := by linarith only [hA,hr]
  intro q C
  rw [show R^(7/5:ℝ) = base R^189 by rw [base_pow hr']; norm_num,
    show R^(4/5:ℝ) = base R^108 by rw [base_pow hr']; norm_num,
    show R^(2/5:ℝ) = base R^54 by rw [base_pow hr']; norm_num]
  exact ⟨ha'.moment,ha'.first,ha'.square,Shell.pressure u X z,hh'.cont,
    fun t h' => ⟨hh'.nonneg t h',hh'.law t h'⟩,ha'.pressure hz e⟩

end DeGregorio.Material

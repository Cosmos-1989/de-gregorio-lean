module
public import DeGregorio.HeightGain

/-! # Sublinear estimates for the true mass, the norm and the integrated strain -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Fisher


open scoped ContDiff

theorem mass_sqrt {A M R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) (hm : M^2 ≤ A*size R) :
    M ≤ A*R^(1/5:ℝ)*L R^2 := by
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg hr)
  have hv := zero_lt_one.trans_le hr
  have hp := zero_lt_one.trans_le ha
  apply le_of_sq_le_sq _ (by positivity)
  have he : (R^(1/5:ℝ))^2 = R^(2/5:ℝ) := by rw [← rpow_mul_natCast hv.le]; norm_num
  rw [mul_pow,mul_pow,he,← pow_mul]
  have hu := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : 2 ≠ 0))
    (show 0 ≤ R^(2/5:ℝ) by positivity)
  apply hm.trans
  rw [size,← mul_assoc]
  exact mul_le_mul hu (pow_le_pow_right₀ hl (by decide)) (zero_le_one.trans (one_le_pow₀ hl))
    (by positivity)

theorem sublinear_height (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (pf : Function.Periodic f (2*π)) (z U K₀ K₁ : ℝ) (hz : f z = 0) (hk : exp 1 ≤ K₀)
    (hc : Fisher.coefficient f z (sSup ((fun x => |deriv f x|) '' Icc 0 (2*π))) ≤ K₁) :
    ∃ A C : ℝ, 1024 ≤ A ∧ 1 ≤ C ∧ ∀ (w u X : ℝ → ℝ → ℝ) (T : ℝ) (_hT : 0 ≤ T)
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
    (_hr : A ≤ R) (_he : R = max (exp 1)
      (sSup ((fun t => Fisher.level (w t) (X t z) K₀ K₁) '' Icc 0 T))),
    let L := 1+log R
    let sup := fun g : ℝ → ℝ => sSup ((fun x => |g x|) '' Icc 0 (2*π))
    ∀ s ∈ Icc 0 T,
      Fisher.mass (w s) ≤ A*R^(1/5:ℝ)*L^2 ∧
      log (K₀+Fisher.norm3 (w s)) ≤ C*(R^(17/30:ℝ)*L^4) ∧
      (∫ t in (0:ℝ)..s, 1+sup (w t)+sup (deriv (u t))) ≤ C*(R^(17/30:ℝ)*L^4) := by
  obtain ⟨p⟩ := plan ⟨hf,pf⟩ U
  refine ⟨p.limit,p.logCost K₀,p.large,(p.gain_one ⟨hf,pf⟩).trans (p.logCost_ge hk),?_⟩
  intro w u X T hT hw hu hx pw pu h₀ he ho hh hif hU m R hm ht hs hr heq
  subst f
  change Fourier.mean (w 0) = m at hm
  subst m
  have h : RegularFlow w u X T :=
    ⟨hT,fun t ht => ⟨⟨hw,hu,pw,pu,hh t ht,he t ht⟩,hx,h₀,ho t ht⟩⟩
  subst R
  intro L sup s h'
  have g := stage_level h ⟨ht,hs⟩ hz hk hc hU
  have hv := (running_mono (h.current_cont hz hk K₁)) h' (right_mem_Icc.mpr h.time) h'.2
  have hh := p.logarithm (g.shrink h') hr hz hk hc hv
  have ha : 1 ≤ p.limit := by linarith only [p.large]
  have hp := ha.trans hr
  exact ⟨mass_sqrt ha hp ((p.bounds g hr).1 s h'),hh.1,
    hh.2.trans (mul_le_mul_of_nonneg_right (p.logCost_ge hk) (zero_le_one.trans (logSize_one hp)))⟩

end DeGregorio.Material

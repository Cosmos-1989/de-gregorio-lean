module
public import DeGregorio.MixedExpansion

/-! # Principal values and the signed source without outer cutoffs -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal ContDiff
namespace DeGregorio.Moment

theorem periodic_ray_pv (n : ℝ → ℝ) {P : ℝ} (hn : Continuous n)
    (hp : Function.Periodic n (2*π)) (hz : n 0 = 0)
    (hb : ∀ x, |n x| ≤ P) (hl : ∀ x y : ℝ, |n x - n y| ≤ P * |x-y|) :
    let F := Ray.profile (3/2) n
    let K := fun r s : ℝ => -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))
    let U := fun r a : ℝ => Ioi 0 ∩ {s : ℝ | a < |s-r|}
    Integrable (fun t => F t^2) ∧ Integrable (fun t => deriv F t ^ 2) ∧ Ray.D F ≠ ⊤ ∧
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn (fun s => n s * K r s) (U r a)) ∧
        Tendsto (fun a => ∫ s in U r a, n s * K r s) (𝓝[>] 0) (𝓝 (g r))) ∧
      IntegrableOn (fun r => n r * g r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * g r) = -(Ray.D F).toReal := by
  have h : Flux.Test n P := ⟨hn,hp,(abs_nonneg _).trans (hb 0),hb,hl⟩
  have hd := Ray.bounded_admissible h hz
  refine ⟨hd.primitive.square,?_,Ray.bounded_pv h hz⟩
  simp only [(Ray.profile_deriv (3/2) hn _).deriv]
  exact hd.derivative.square

theorem moment_expansion {w u : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hu : ContDiff ℝ ∞ u)
    (pw : Function.Periodic w (2*π)) (pu : Function.Periodic u (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => ((deriv u x : ℝ) : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (w x : ℂ)) k)
    {z : ℝ} (hz : w z = 0) :
    let n := fun r => w (z+r)
    let g := fun s => -w (z-s)
    let F := Ray.profile (3/2) n
    let G := Ray.profile (3/2) g
    let K := fun r s : ℝ => (log (1 + r/s) - r/(r+s)) / r^3
    let μ := (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))
    let j := fun x => Real.sign x * w (z+x) / x^2 * (deriv u (z+x) - (u (z+x)-u z)/x)
    Ray.D F ≠ ⊤ ∧ Ray.D G ≠ ⊤ ∧ Integrable j ∧
    Integrable (fun p : ℝ × ℝ => n p.1 * g p.2 / (p.1+p.2)^3) μ ∧
    Integrable (fun p : ℝ × ℝ => n p.1 * g p.2 * K p.1 p.2) μ ∧
    Integrable (fun p : ℝ × ℝ => g p.1 * n p.2 * K p.1 p.2) μ ∧
    π * (2 * ∫ x, j x) = (Ray.D F).toReal + (Ray.D G).toReal +
      2 * ((∫ p : ℝ × ℝ, n p.1 * g p.2 * K p.1 p.2 ∂μ) +
           (∫ p : ℝ × ℝ, g p.1 * n p.2 * K p.1 p.2 ∂μ)) := by
  intro n g F G K μ j
  have hf : SmoothDatum w := ⟨hw,pw⟩
  have hv : SmoothDatum u := ⟨hu,pu⟩
  have hn := ray_admissible hf hz right
  have hg := ray_admissible hf hz left
  have en : oriented 1 w z = n := by funext r; simp [oriented,n]
  have eg : oriented (-1) w z = g := by funext r; simp [oriented,g,sub_eq_add_neg]
  rw [en] at hn
  rw [eg] at hg
  obtain ⟨_,_,hi,he⟩ := source_cost hf hv hh hz
  rw [en,eg,← Mixed.physical_K hn hg,← Mixed.physical_K hg hn] at he
  refine ⟨hn.finite,hg.finite,hi,?_,?_,?_,?_⟩
  · simpa only [Mixed.tensor,Mixed.cubic,add_zero,div_eq_mul_inv,one_mul] using!
      (show Integrable (fun p : ℝ × ℝ => n p.1 * g p.2 * Mixed.cubic 0 p.1 p.2) μ from
        (Mixed.cubic_kernel le_rfl).integral hn hg)
  · simpa only [Mixed.offset,add_zero] using!
      (show Integrable (fun p : ℝ × ℝ => n p.1 * g p.2 * Mixed.offset 0 p.1 p.2) μ from
        (Mixed.offset_kernel le_rfl).integral hn hg)
  · simpa only [Mixed.offset,add_zero] using!
      (show Integrable (fun p : ℝ × ℝ => g p.1 * n p.2 * Mixed.offset 0 p.1 p.2) μ from
        (Mixed.offset_kernel le_rfl).integral hg hn)
  simp only [Mixed.physical,Mixed.tensor,Mixed.offset,add_zero] at he
  exact he

end DeGregorio.Moment

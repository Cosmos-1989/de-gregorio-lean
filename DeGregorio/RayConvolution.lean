module
public import DeGregorio.RayCurrent

/-!
# Passing from a two-variable kernel to an integral of correlations
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Ray

theorem even_integral {H : ℝ → ℝ} (he : ∀ h, H (-h) = H h)
    (hi : IntegrableOn H (Ioi 0)) :
    Integrable H ∧ (∫ h, H h) = 2 * ∫ h in Ioi (0 : ℝ), H h := by
  have hm := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hn : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hs : (Neg.neg : ℝ → ℝ) ⁻¹' (Iio 0) = Ioi 0 := by ext x; simp
  have hj : IntegrableOn H (Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio,← hm.integrableOn_comp_preimage hn,hs]
    simpa only [Function.comp_def,he] using hi
  have hk := hm.setIntegral_preimage_emb hn H (Iio 0)
  rw [hs] at hk
  simp only [he] at hk
  refine ⟨integrableOn_univ.mp (by rw [← Iic_union_Ioi (a := (0:ℝ))]; exact hj.union hi),?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi hj hi,integral_Iic_eq_integral_Iio, ← hk,two_mul]

theorem Decay.abs {X : ℝ → ℝ} (x : Decay X) : Decay (fun t => |X t|) := by
  obtain ⟨a,M,q,hq,h₁,h₂⟩ := x.bounds
  exact ⟨x.cont.abs, a,M,q,hq, fun t ht => (abs_abs _).le.trans (h₁ t ht),
    fun t ht => (abs_abs _).le.trans (h₂ t ht)⟩

theorem kernel_integrable {X H : ℝ → ℝ} (x : Decay X) (h : Integrable H) :
    Integrable (fun a => H a * corr X X a) := by
  obtain ⟨K,hK⟩ := x.corr_bound x
  have hi := h.bdd_mul (c := K) (x.corr_cont x).aestronglyMeasurable
    (Eventually.of_forall fun a => by rw [norm_eq_abs]; exact hK _)
  simpa only [mul_comm] using hi

def convolution (X H : ℝ → ℝ) (z : ℝ × ℝ) := X z.1 * X z.2 * H (z.2-z.1)

theorem convolution_integral {X H : ℝ → ℝ} (x : Decay X) (hm : Measurable H)
    (hi : Integrable H) :
    Integrable (convolution X H) plane ∧
      (∫ z, convolution X H z ∂plane) = ∫ h, H h * corr X X h := by
  have hp := measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ)
  have he : MeasurableEmbedding (fun z : ℝ × ℝ => (z.1,z.1+z.2)) :=
    (MeasurableEquiv.shearAddRight ℝ).measurableEmbedding
  let G := fun z : ℝ × ℝ => convolution X H (z.1,z.1+z.2)
  have hc := x.cont.measurable
  have hm' : Measurable (convolution X H) :=
    ((hc.comp measurable_fst).mul (hc.comp measurable_snd)).mul
      (hm.comp (measurable_snd.sub measurable_fst))
  have hg (t h : ℝ) : G (t,h) = X t * X (t+h) * H h := by simp [G,convolution]
  have hG : Integrable G plane := by
    refine (integrable_prod_iff' (hm'.comp hp.measurable).aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun h => ?_),?_⟩
    · change Integrable (fun t => G (t,h))
      simp only [hg]
      exact (x.cross_integrable x h).mul_const _
    · change Integrable (fun h => ∫ t, ‖G (t,h)‖)
      have hi' := kernel_integrable x.abs hi.abs
      unfold corr at hi'
      simp only [hg,norm_eq_abs,abs_mul,integral_mul_const]
      simpa only [mul_comm] using hi'
  refine ⟨(hp.integrable_comp_emb he).mp hG, ?_⟩
  rw [← hp.integral_comp he (convolution X H)]
  refine (integral_prod_symm _ hG).trans ?_
  simp only [hg,corr,integral_mul_const,mul_comm (H _)]

end DeGregorio.Ray

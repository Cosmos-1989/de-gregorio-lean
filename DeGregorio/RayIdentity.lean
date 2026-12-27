module
public import DeGregorio.RayConvolution

/-!
# An ordinary integral identity for the symmetric kernels

After passing to displacement, the product of the kernel and the
density correlation differs from the negative energy by an exact
derivative. Both endpoint terms vanish. All integrals in this proof
are absolutely convergent.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace DeGregorio.Ray

theorem Signal.shift {F G : ℝ → ℝ} (s : Signal F G) :
    Integrable (byShift F) ∧ (D F).toReal = 2 * ∫ h in Ioi (0 : ℝ), byShift F h := by
  have hf := s.profile.cont.measurable
  have hi := s.profile.square
  have hm := byShift_meas hf
  have hI := (split_bound hm (byShift_nonneg _)
    (byShift_far hf hi) (fun _ hx => byShift_near hi s.derivative.cont s.derivative.square
      s.equation hx)).1
  have he (h : ℝ) : byShift F (-h) = byShift F h := by
    rw [byShift,byShift,shift_even,kernel_even]
  exact ⟨hI,(shift_formula hf hi hI).2.trans (even_integral he hI.integrableOn).2⟩

theorem System.formula {α c : ℝ} {F G X H B : ℝ → ℝ} (p : System α c H B)
    (s : Signal F G) (x : Decay X) (hx : ∀ t, X t = G t + α*F t)
    (hm : Measurable H) (he : ∀ h, H (-h) = H h) :
    Integrable (convolution X H) plane ∧
    (∫ z, convolution X H z ∂plane) = -c * (D F).toReal := by
  have hi := (even_integral he p.int).1
  obtain ⟨hI,hE⟩ := convolution_integral x hm hi
  obtain ⟨hs,hd⟩ := s.shift
  have hh (h : ℝ) : H (-h) * corr X X (-h) = H h * corr X X h := by rw [he,corr_symm]
  have hc : IntegrableOn (fun h => H h * corr X X h) (Ioi 0) :=
    (kernel_integrable x hi).integrableOn
  have hj := (hs.integrableOn (s := Ioi 0)).integrable.const_mul c
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto (p.current_near s)
    (fun h hr => p.current_deriv s x hx hr) (hc.integrable.add hj) (p.current_far s)
  rw [p.current_zero s, sub_zero, integral_add hc.integrable hj, integral_const_mul] at ht
  refine ⟨hI,?_⟩
  rw [hE,(even_integral (H := fun h => H h * corr X X h) hh hc).2,hd]
  linarith only [ht]

theorem Admissible.formula {α c : ℝ} {n H B : ℝ → ℝ} (h : Admissible α n)
    (p : System α c H B) (hm : Measurable H) (he : ∀ h, H (-h) = H h) :
    Integrable (convolution (transformed α n) H) plane ∧
    (∫ z, convolution (transformed α n) H z ∂plane) = -c * (D (profile α n)).toReal :=
  p.formula h.signal h.value (fun _ => (sub_add_cancel _ _).symm) hm he

end DeGregorio.Ray

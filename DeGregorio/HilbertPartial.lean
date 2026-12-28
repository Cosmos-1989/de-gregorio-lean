module
public import DeGregorio.HilbertContinuity
public import DeGregorio.JointDerivative

/-! # Differentiation in the parameter by uniqueness of Fourier coefficients -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Operators
open Line Fourier

open scoped ContDiff

open Characteristics

theorem coeff_deriv {v a : Field} (hv : Continuous (Function.uncurry v))
    (ha : Continuous (Function.uncurry a)) (hd : ∀ s x, HasDerivAt (fun t => v t x) (a s x) s)
    (n : ℤ) (t : ℝ) :
    HasDerivAt (fun s => coeff (v s) n) (coeff (a t) n) t := by
  let F := fun (b : Field) (s x : ℝ) => basis (-n) x * (b s x : ℂ)
  have hc {b : Field} (h : Continuous (Function.uncurry b)) :
      Continuous (Function.uncurry (F b)) :=
    ((basis_continuous (-n)).comp continuous_snd).mul h.ofReal
  have h := differentiate_period (hc hv) (hc ha)
    (fun s x => (hd s x).ofReal_comp.const_mul (basis (-n) x)) t
  simp_rw [integral_formula]
  exact h.const_smul (1 / (2 * π) : ℝ)

def primitive (a : Field) : Field := fun t x => ∫ r in (0:ℝ)..t, a r x

theorem primitive_cont {a : Field} (h : Continuous (Function.uncurry a)) :
    Continuous (Function.uncurry (primitive a)) := by
  let g := fun p : (ℝ × ℝ) × ℝ => (p.1.1*p.2,p.1.2)
  have hg : Continuous g := by unfold g; fun_prop
  have he : Function.uncurry (primitive a) =
      fun p : ℝ × ℝ => p.1 * (∫ r in (0:ℝ)..1, a (p.1*r) p.2) := by
    funext p
    change (∫ t in (0:ℝ)..p.1, a t p.2) = p.1 • ∫ r in (0:ℝ)..1, a (p.1*r) p.2
    rw [intervalIntegral.smul_integral_comp_mul_left (fun t => a t p.2) p.1,mul_zero,mul_one]
  rw [he]
  exact continuous_fst.mul (average_continuous (h.comp hg) 0 1)

theorem primitive_deriv {a : Field} (h : Continuous (Function.uncurry a)) (t x : ℝ) :
    HasDerivAt (fun s => primitive a s x) (a t x) t := by
  have c : Continuous (fun s => a s x) := h.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

variable {w : Field} (h : Smooth w) (p : Periodic w)
include h p

theorem slice (t : ℝ) : Continuous (strain w t) ∧ Function.Periodic (strain w t) (2*π) ∧
    Hilbert (w t) (strain w t) := realizes ⟨h.space t,p t⟩

/-- Integrate the proposed time derivative first. Its primitive has exactly
the coefficients of the difference of the two transforms. -/
theorem fundamental (t : ℝ) :
    primitive (strain (dt w)) t = fun x => strain w t x - strain w 0 x := by
  let a := strain (dt w)
  have ca : Continuous (Function.uncurry a) := continuous_strain h.time_smooth p.time
  have cp := primitive_cont ca
  have pp : Function.Periodic (primitive a t) (2*π) := by
    intro x
    apply intervalIntegral.integral_congr
    intro s _
    exact (slice h.time_smooth p.time s).2.1 x
  obtain ⟨ct,pt,ht⟩ := slice h p t
  obtain ⟨cz,pz,hz⟩ := slice h p 0
  refine continuous_ext (cp.comp (continuous_const.prodMk continuous_id))
    (ct.sub cz) pp (pt.sub pz) (fun n => ?_)
  have hd (s : ℝ) : HasDerivAt
      (fun r => coeff (primitive a r) n - hilbertSymbol n * coeff (w r) n) 0 s := by
    have d := (coeff_deriv cp ca (primitive_deriv ca) n s).fun_sub
      ((h.coeff_time n s).const_mul (hilbertSymbol n))
    rw [show coeff (a s) n = _ from (slice h.time_smooth p.time s).2.2 n,sub_self] at d
    exact d
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have c₀ : coeff (primitive a 0) n = 0 := by simp [integral_formula,primitive]
  rw [c₀,zero_sub] at he
  rw [coeff_sub ct cz,ht n,hz n]
  exact (sub_eq_iff_eq_add.mp he).trans (by ring)

theorem partial_time (t x : ℝ) :
    HasDerivAt (fun s => strain w s x) (strain (dt w) t x) t := by
  have d := primitive_deriv (continuous_strain h.time_smooth p.time) t x
  have e : (fun s => strain w s x) =
      fun s => primitive (strain (dt w)) s x + strain w 0 x := by
    funext s
    rw [fundamental h p s,sub_add_cancel]
  rw [e]
  exact d.add_const _

end DeGregorio.Operators

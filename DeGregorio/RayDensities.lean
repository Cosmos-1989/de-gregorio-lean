module
public import DeGregorio.PhysicalKernel

/-!
# The symmetrized integrands in the original radii

The ordinary pole in each ordered density cancels on addition of
the reverse order. The diagonal itself has product measure zero.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Ray

def oneKernel (r s : ℝ) :=
  (r+s)/(r^2*s^2) + log (|r-s|/s)/r^3 + log (|r-s|/r)/s^3

def pairKernel (r s : ℝ) :=
  (1/r^4-1/s^4)/(s-r) + 1/r^4/s + 1/s^4/r -
    2/r^5 * log (s/|r-s|) - 2/s^5 * log (r/|r-s|)

def rawOne (r s : ℝ) :=
  -1/r^2 * (1/(r-s) - 1/r * log (|r-s|/s))

def rawPair (r s : ℝ) :=
  1/r^4 * (1/(s-r) + 1/s - 2/r * log (s/|r-s|))

theorem quadrant_regular :
    ∀ᵐ z ∂quadrant, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2 := by
  have hm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2} :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_ne_fun continuous_fst continuous_snd).measurableSet)
  rw [Measure.ae_prod_iff_ae_ae hm]
  have hh : ∀ᵐ x ∂ray, 0 < x := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hh] with x hx
  filter_upwards [hh,ray.ae_ne x] with y hy he
  exact ⟨hx,hy,he.symm⟩

theorem log_ratio {r s : ℝ} (hs : 0 < s) :
    log (1 - r/s) = log (|r-s| / s) := by
  rw [← log_abs,show 1-r/s = (s-r)/s by field_simp, abs_div,abs_of_pos hs,abs_sub_comm]

theorem one_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    kernel 1 (fun x => x) r s = oneKernel r s := by
  norm_num [kernel,reduced,oneKernel]
  rw [log_ratio hs, log_ratio hr,abs_sub_comm s r]
  field_simp
  ring

theorem pair_eq {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    kernel 2 (fun x => x+x^2/2) r s = pairKernel r s := by
  have hh := sub_ne_zero.mpr hne.symm
  norm_num [kernel,reduced,pairKernel]
  rw [log_ratio hs,log_ratio hr,abs_sub_comm s r,
    show log (s/|r-s|) = -log (|r-s|/s) by rw [← log_inv,inv_div],
    show log (r/|r-s|) = -log (|r-s|/r) by rw [← log_inv,inv_div]]
  field_simp
  ring

theorem rawOne_sym {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) :
    rawOne r s + rawOne s r = oneKernel r s := by
  unfold rawOne oneKernel
  rw [abs_sub_comm s r, ← neg_sub r s]
  have hh := sub_ne_zero.mpr hne
  field_simp
  ring

theorem rawPair_sym (r s : ℝ) :
    rawPair r s + rawPair s r = pairKernel r s := by
  unfold rawPair pairKernel
  rw [abs_sub_comm s r, ← neg_sub r s, div_neg,div_neg]
  ring

theorem physical_transfer {n : ℝ → ℝ} {K L : ℝ → ℝ → ℝ} {c : ℝ}
    (he : ∀ r s, 0 < r → 0 < s → r ≠ s → K r s = L r s)
    (hi : Integrable (physical n K) quadrant ∧ (∫ z, physical n K z ∂quadrant) = c) :
    Integrable (physical n L) quadrant ∧ (∫ z, physical n L z ∂quadrant) = c := by
  have hm : physical n K =ᵐ[quadrant] physical n L := by
    filter_upwards [quadrant_regular] with z hz
    rw [physical,physical,he _ _ hz.1 hz.2.1 hz.2.2]
  exact ⟨(integrable_congr hm).mp hi.1,(integral_congr_ae hm.symm).trans hi.2⟩

end DeGregorio.Ray

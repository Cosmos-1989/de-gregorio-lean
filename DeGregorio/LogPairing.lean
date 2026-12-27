module
public import DeGregorio.Forms
public import DeGregorio.LogPlane

/-!
# Bilinear forms with bounded kernels on the logarithmic plane

Keeping a uniform kernel bound separates convergence from the
subsequent differential identities. Neither density has a sign here.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Mixed

def tensor (f g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (z : ℝ × ℝ) := f z.1 * g z.2 * L z.1 z.2

def pairing (f g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) := ∫ z, tensor f g L z ∂plane

structure Controlled (L : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry L)
  bound : ∃ C : ℝ, ∀ x y : ℝ, |L x y| ≤ C

variable {f g : ℝ → ℝ} {L M : ℝ → ℝ → ℝ}

theorem tensor_meas (hf : Measurable f) (hg : Measurable g) (hl : Measurable (Function.uncurry L)) :
    Measurable (tensor f g L) :=
  ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).mul hl

namespace Controlled
variable (h : Controlled L)
include h

theorem sub (k : Controlled M) : Controlled (fun x y => L x y - M x y) := by
  obtain ⟨A,ha⟩ := h.bound
  obtain ⟨B,hb⟩ := k.bound
  exact ⟨h.meas.sub k.meas,A+B,fun x y =>
    (abs_sub _ _).trans (add_le_add (ha x y) (hb x y))⟩

theorem add (k : Controlled M) : Controlled (fun x y => L x y + M x y) := by
  obtain ⟨A,ha⟩ := h.bound
  obtain ⟨B,hb⟩ := k.bound
  exact ⟨h.meas.add k.meas,A+B,fun x y =>
    (abs_add_le _ _).trans (add_le_add (ha x y) (hb x y))⟩

theorem scale (c : ℝ) : Controlled (fun x y => c * L x y) := by
  obtain ⟨A,ha⟩ := h.bound
  refine ⟨measurable_const.mul h.meas,|c| * A,fun x y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha x y) (abs_nonneg _)

theorem flip : Controlled (fun x y => L y x) := by
  obtain ⟨A,ha⟩ := h.bound
  exact ⟨h.meas.comp measurable_swap,A,fun x y => ha y x⟩

theorem integral (hf : Integrable f) (hg : Integrable g) :
    Integrable (tensor f g L) plane := by
  obtain ⟨A,ha⟩ := h.bound
  have hi := (hf.mul_prod hg).bdd_mul (c := A) h.meas.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [norm_eq_abs]; exact ha z.1 z.2)
  exact hi.congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem pair_add (k : Controlled M) (hf : Integrable f) (hg : Integrable g) :
    pairing f g (fun x y => L x y + M x y) = pairing f g L + pairing f g M := by
  rw [pairing,pairing,pairing,← integral_add (h.integral hf hg) (k.integral hf hg)]
  simp only [tensor,mul_add]

theorem pair_sub (k : Controlled M) (hf : Integrable f) (hg : Integrable g) :
    pairing f g (fun x y => L x y - M x y) = pairing f g L - pairing f g M := by
  rw [pairing,pairing,pairing,← integral_sub (h.integral hf hg) (k.integral hf hg)]
  simp only [tensor,mul_sub]

end Controlled

theorem pair_scale (f g : ℝ → ℝ) (L : ℝ → ℝ → ℝ) (c : ℝ) :
    pairing f g (fun x y => c * L x y) = c * pairing f g L := by
  rw [pairing,pairing,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

end DeGregorio.Mixed

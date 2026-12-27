module
public import DeGregorio.JetCompact

/-! # Local uniform convergence on the open time strip -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

abbrev Plane := ℝ × ℝ

abbrev region (B : ℝ) : Set Plane := domain B ×ˢ (univ : Set ℝ)

theorem open_region (B : ℝ) : IsOpen (region B) := isOpen_Ioo.prod isOpen_univ

def grad (a b : ℝ) : Plane →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem grad_apply (a b : ℝ) (p : Plane) : grad a b p = a*p.1 + b*p.2 := rfl

theorem grad_rep {f : Field} (hf : Smooth f) (p : Plane) :
    fderiv ℝ (Function.uncurry f) p = grad (dt f p.1 p.2) (dx f p.1 p.2) := by
  apply ContinuousLinearMap.ext
  intro z
  rw [grad_apply,hf.t_repr,hf.x_repr]
  have h (L : Plane →L[ℝ] ℝ) :
      L z = L (1,0)*z.1 + L (0,1)*z.2 := by
    have e : z = z.1 • ((1,0):Plane) + z.2 • ((0,1):Plane) := by ext <;> simp
    nth_rw 1 [e]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  exact h _

variable {B : ℝ} {f : SeqField}

theorem AllJets.lipschitz (h : AllJets (domain B) f) :
    ∃ C : ℝ, ∀ n, ∀ p ∈ region B, ∀ q ∈ region B,
      dist (Function.uncurry (f n) p) (Function.uncurry (f n) q) ≤ C*dist p q := by
  obtain ⟨a,ha,ea⟩ := h.D.bounds
  obtain ⟨b,hb,eb⟩ := h.X.bounds
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨a*‖A‖ + b*‖L‖,fun n p hp q hq => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  have cv : Convex ℝ (region B) := (convex_Ioo _ _).prod convex_univ
  refine cv.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (h.reg n).1.toDiff x) ?_ hq hp
  intro x hx
  rw [grad_rep (h.reg n).1,grad]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_right (ea n _ hx.1 x.2) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (eb n _ hx.1 x.2) (norm_nonneg _))

theorem AllJets.uniform (h : AllJets (domain B) f) :
    TendstoLocallyUniformlyOn (fun n => Function.uncurry (f n))
      (Function.uncurry (limit f)) along (region B) := by
  obtain ⟨_,e⟩ := h.lipschitz
  exact local_limit (fun x hx => h.value hx.1 x.2) e

theorem AllJets.cont (h : AllJets (domain B) f) :
    ContinuousOn (Function.uncurry (limit f)) (region B) :=
  h.uniform.continuousOn (Eventually.frequently (Eventually.of_forall
    fun n => (ContDiff.continuous (h.reg n).1).continuousOn))

end DeGregorio.Galerkin

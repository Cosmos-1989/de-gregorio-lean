module
public import DeGregorio.LogPairing

/-!
# Two integrations by parts on the logarithmic plane

A drive X = F' + αF covers both the original density (α = 3/2)
and a derivative of the primitive (α = 0). All intermediate kernels
are bounded. The primitive and its derivative in each one-variable
integration are in L¹, so their boundary contribution is zero.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Mixed

structure Drive (α : ℝ) (F X : ℝ → ℝ) : Prop where
  profile : Integrable F
  input : Integrable X
  equation : ∀ x, HasDerivAt F (X x - α * F x) x

structure Transfer (α : ℝ) (L R M : ℝ → ℝ → ℝ) : Prop where
  start : Controlled L
  middle : Controlled R
  finish : Controlled M
  snd : ∀ x y, HasDerivAt (L x) (α * L x y - R x y) y
  fst : ∀ x y, HasDerivAt (fun t => R t y) (α * R x y - M x y) x

variable {α : ℝ} {F G X Y : ℝ → ℝ} {L R M : ℝ → ℝ → ℝ}

theorem Controlled.section_int (h : Controlled L) {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun y => f y * L x y) := by
  obtain ⟨C,hC⟩ := h.bound
  have hm : Measurable (L x) := h.meas.comp (measurable_const.prodMk measurable_id)
  have hi := hf.bdd_mul (c := C) hm.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [norm_eq_abs]; exact hC x y)
  exact hi.congr (Eventually.of_forall fun _ => mul_comm _ _)

theorem move (d : Drive α G Y) (l : Controlled L) (r : Controlled R)
    (h : ∀ x y, HasDerivAt (L x) (α * L x y - R x y) y) (x : ℝ) :
    (∫ y, Y y * L x y) = ∫ y, G y * R x y := by
  have hi := l.section_int d.input x
  have hj := r.section_int d.profile x
  have he (y : ℝ) :
      HasDerivAt (fun t => G t * L x t) (Y y * L x y - G y * R x y) y := by
    refine ((d.equation y).fun_mul (h x y)).congr_deriv ?_
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable he
    (hi.sub hj) (l.section_int d.profile x)
  rwa [integral_sub hi hj,sub_eq_zero] at hz

theorem pair_move (d : Drive α G Y) (l : Controlled L) (r : Controlled R)
    (h : ∀ x y, HasDerivAt (L x) (α * L x y - R x y) y) (hx : Integrable X) :
    pairing X Y L = pairing X G R := by
  rw [pairing,pairing,integral_prod _ (l.integral hx d.input),
    integral_prod _ (r.integral hx d.profile)]
  simp only [tensor,mul_assoc,integral_const_mul,move d l r h]

theorem pair_flip (F G : ℝ → ℝ) (L : ℝ → ℝ → ℝ) :
    pairing F G (fun x y => L y x) = pairing G F L := by
  rw [pairing,pairing,← integral_prod_swap (tensor G F L)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [tensor,Prod.fst_swap,Prod.snd_swap,mul_comm (F z.1)])

theorem Transfer.apply (h : Transfer α L R M) (d : Drive α F X) (e : Drive α G Y) :
    pairing X Y L = pairing F G M := by
  rw [pair_move e h.start h.middle h.snd d.input,← pair_flip G X R,← pair_flip G F M]
  exact pair_move d h.middle.flip h.finish.flip (fun x y => h.fst y x) e.profile

theorem density_drive {f : ℝ → ℝ} (hf : Ray.Admissible (3/2) f) :
    Drive (3/2) (Ray.profile (3/2) f) (Ray.transformed (3/2) f) :=
  ⟨hf.primitive.integrable,hf.value.integrable,Ray.profile_deriv _ hf.cont⟩

theorem gradient_drive {F G : ℝ → ℝ} (h : Ray.Signal F G) :
    Drive 0 F G := by
  refine ⟨h.profile.integrable,h.derivative.integrable,?_⟩
  simpa only [zero_mul,sub_zero] using h.equation

end DeGregorio.Mixed

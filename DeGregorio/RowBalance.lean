module
public import DeGregorio.Correlation
public import DeGregorio.SmoothParts

/-!
# The balance law before taking singular limits

Write the velocity increment as the difference of two correlations.
Integration by parts in the first coordinate places both derivatives
in conservative form. Differentiating the cutoff weight gives the
factor four in the interior.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace DeGregorio.Flux

def rowRate (p n : Field) (t r : ℝ) :=
  row (dt p t) (n t) r + row (p t) (dt n t) r

def source (p n A D u : ℝ → ℝ) (r : ℝ) :=
  (row A n r + row p D r - 4/r * edge p n u r) / r^4

theorem conservative {u p : Field} (hu : Smooth u) (hp : Smooth p) (t : ℝ) :
    adv u p t = dt p t + deriv (u t * p t) := by
  funext x
  simp only [adv, material, Pi.add_apply,
    ((hu.space_deriv t x).mul (hp.space_deriv t x)).deriv]
  ring

theorem sm_times {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g) :
    SmoothDatum (f*g) :=
  ⟨hf.1.mul hg.1, fun x => by simp only [Pi.mul_apply,hf.2 x,hg.2 x]⟩

structure Densities (p n u : Field) : Prop where
  first : Smooth p
  second : Smooth n
  vel : Smooth u
  pper : Periodic p
  nper : Periodic n
  uper : Periodic u

namespace Densities
variable {p n u : Field} (h : Densities p n u)
include h

theorem edge_rate (t r : ℝ) :
    HasDerivAt (edge (p t) (n t) (u t))
      (row (adv u p t) (n t) r + row (p t) (adv u n t) r - rowRate p n t r) r := by
  have hp : SmoothDatum (p t) := ⟨h.first.space t,h.pper t⟩
  have hn : SmoothDatum (n t) := ⟨h.second.space t,h.nper t⟩
  have hu : SmoothDatum (u t) := ⟨h.vel.space t,h.uper t⟩
  have hup := sm_times hu hp
  have hun := sm_times hu hn
  have he := (row_separation hp.1.continuous hun r).fun_sub
    (row_separation hup.1.continuous hn r)
  refine he.congr_deriv ?_
  rw [conservative h.vel h.first, conservative h.vel h.second,
    row_add_left (h.first.time_smooth.space t).continuous hn.1.continuous
      hup.derivative.1.continuous,
    row_add_right hp.1.continuous (h.second.time_smooth.space t).continuous
      hun.derivative.1.continuous, rowRate]
  linarith only [row_parts hup hn r]

theorem weighted_rate (t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun z => edge (p t) (n t) (u t) z / z^4)
      (source (p t) (n t) (adv u p t) (adv u n t) (u t) r - rowRate p n t r / r^4) r := by
  refine ((h.edge_rate t r).div ((hasDerivAt_id' r).pow 4)
    (by change r^4 ≠ 0; positivity)).congr_deriv ?_
  simp only [Pi.pow_apply, source]
  norm_num
  field_simp
  ring

theorem rate_cont : Continuous (Function.uncurry (rowRate p n)) := by
  have ht : Continuous (fun z : ℝ × ℝ => z.1) := continuous_fst
  exact (((sm_joint h.first.time_smooth).shift ht).row_cont
    ((sm_joint h.second).shift ht) continuous_snd).add
    (((sm_joint h.first).shift ht).row_cont ((sm_joint h.second.time_smooth).shift ht)
      continuous_snd)

end Densities

theorem adv_joint {u p : Field} (hu : Smooth u) (hp : Smooth p) : Joint (adv u p) :=
  Continuous.add (Continuous.add (sm_joint hp.time_smooth)
    (Continuous.mul (sm_joint hu) (sm_joint hp.space_smooth)))
    (Continuous.mul (sm_joint hu.space_smooth) (sm_joint hp))

theorem source_cont {X : Type*} [TopologicalSpace X] {p n A D u : X → ℝ → ℝ}
    (hp : Joint p) (hn : Joint n) (ha : Joint A) (hd : Joint D) (hu : Joint u)
    {r : X → ℝ} (hr : Continuous r) (hr' : ∀ x, 0 < r x) :
    Continuous (fun z => source (p z) (n z) (A z) (D z) (u z) (r z)) :=
  (((ha.row_cont hn hr).add (hp.row_cont hd hr)).sub
    ((continuous_const.div hr (fun x => (hr' x).ne')).mul (hp.edge_cont hn hu hr))).div
      (hr.pow 4) (fun x => pow_ne_zero _ (hr' x).ne')

end DeGregorio.Flux

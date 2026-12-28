module
public import DeGregorio.FlowLevels
public import DeGregorio.OrderedChange

/-! # Half-open representatives and invariance of the boundary sum -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

def rep (x : ℝ) := toIcoMod two_pi_pos 0 x

theorem rep_mem (x : ℝ) : rep x ∈ Ico 0 (2*π) := by
  simpa only [rep,zero_add] using toIcoMod_mem_Ico two_pi_pos 0 x

theorem rep_eq {x : ℝ} (h : x ∈ Ico 0 (2*π)) : rep x = x :=
  (toIcoMod_eq_self two_pi_pos).mpr (by simpa only [zero_add] using h)

theorem rep_periodic {f : ℝ → ℝ} (hp : Function.Periodic f (2*π)) (x : ℝ) :
    f (rep x) = f x := by
  rw [rep,toIcoMod]
  exact (hp.zsmul _).sub_eq x

theorem rep_inj {a x y : ℝ} (hx : x ∈ Ico a (a+2*π)) (hy : y ∈ Ico a (a+2*π))
    (he : rep x = rep y) : x = y := by
  have hh := congrArg (toIcoMod two_pi_pos a) he
  rwa [rep,rep,toIcoMod_toIcoMod,toIcoMod_toIcoMod,
    (toIcoMod_eq_self two_pi_pos).mpr hx,(toIcoMod_eq_self two_pi_pos).mpr hy] at hh

variable {w u X : Field} {T : ℝ}

theorem rep_injective (h : RegularFlow w u X T) :
    InjOn (fun z => rep (X T z)) (Ico 0 (2*π)) := by
  intro x hx y hy he
  apply h.increasing.injective
  apply rep_inj (a:=X T 0) _ _ he
  · exact h.period_iff.mpr (by simpa only [zero_add] using hx)
  exact h.period_iff.mpr (by simpa only [zero_add] using hy)

theorem rep_onto (h : RegularFlow w u X T) :
    SurjOn (fun z => rep (X T z)) (Ico 0 (2*π)) (Ico 0 (2*π)) := by
  intro y hy
  obtain ⟨x,hx⟩ := h.onto (toIcoMod two_pi_pos (X T 0) y)
  have hm : X T x ∈ Ico (X T 0) (X T 0 + 2*π) := by
    rw [hx]
    exact toIcoMod_mem_Ico two_pi_pos _ _
  refine ⟨x,by simpa only [zero_add] using h.period_iff.mp hm,?_⟩
  change rep (X T x) = y
  rw [hx,rep,toIcoMod_toIcoMod]
  exact rep_eq hy

def labelEquiv (h : RegularFlow w u X T) : Ico 0 (2*π) ≃ Ico 0 (2*π) :=
  Equiv.ofBijective (fun z => ⟨rep (X T z),rep_mem _⟩)
    ⟨fun x y he => Subtype.ext (rep_injective h x.property y.property (congrArg Subtype.val he)),
      fun y => by
        obtain ⟨x,hx,he⟩ := rep_onto h y.property
        exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

theorem material_sum {f g : ℝ → ℝ} (h : RegularFlow w u X T)
    (hf : Function.support f ⊆ Ico 0 (2*π)) (hg : Function.support g ⊆ Ico 0 (2*π))
    (he : ∀ z ∈ Ico 0 (2*π), g (rep (X T z)) = f z) : (∑' x, g x) = ∑' z, f z := by
  rw [← tsum_subtype_eq_of_support_subset hg,← tsum_subtype_eq_of_support_subset hf,
    ← (labelEquiv h).tsum_eq]
  exact tsum_congr fun z => he z z.property

/-- A snapshot, which may come from a profile different from the one
generating the velocity. -/
structure Carried (X : Field) (T : ℝ) (f v : ℝ → ℝ) : Prop where
  initial : SmoothDatum f
  final : SmoothDatum v
  law : ∀ y, v (X T y) = f y * dx X T y

theorem true_carried (h : RegularFlow w u X T) : Carried X T (w 0) (w T) :=
  ⟨h.profile_initial,h.profile_final,h.advect⟩

namespace Carried
variable {f v : ℝ → ℝ} (p : Carried X T f v) (h : RegularFlow w u X T)
include p h

theorem zero (z : ℝ) : v (X T z) = 0 ↔ f z = 0 := by
  rw [p.law,mul_eq_zero,or_iff_left (h.jac_pos z).ne']

theorem derivative {z : ℝ} (hz : f z = 0) :
    deriv v (X T z) = deriv f z := by
  have hd := ((contDiff_infty_iff_deriv.mp p.final.1).1 (X T z)).hasDerivAt
  have hi := ((contDiff_infty_iff_deriv.mp p.initial.1).1 z).hasDerivAt
  have hh := (hd.comp z (h.final.smooth.space_deriv T z)).deriv
  have he : v ∘ X T = fun y => f y * dx X T y := funext p.law
  rw [he,(hi.fun_mul (h.final.smooth.space_smooth.space_deriv T z)).deriv,hz,
    zero_mul,add_zero] at hh
  exact mul_right_cancel₀ (h.jac_pos z).ne' hh.symm

theorem slope_eq {z : ℝ} (hz : z ∈ Ico 0 (2*π)) :
    Flux.slope v (rep (X T z)) = Flux.slope f z := by
  unfold Flux.slope
  simp only [rep_mem,hz,true_and,rep_periodic p.final.2,
    rep_periodic p.final.derivative.2,p.zero h]
  split
  · rename_i hh
    rw [p.derivative h hh]
  rfl

theorem sum (g : ℝ → ℝ) (hg : Function.Periodic g (2*π)) :
    mainTerm v g = mainTerm f (fun z => g (X T z)) := by
  unfold mainTerm
  congr 1
  apply material_sum h
  · intro x hx
    by_contra he
    exact hx (by simp [coefficient,Flux.slope,he])
  · intro x hx
    by_contra he
    exact hx (by simp [coefficient,Flux.slope,he])
  intro z hz
  rw [coefficient,p.slope_eq h hz,rep_periodic hg]
  rfl

theorem coefficient_eq : logCoeff v = (∑' z, Flux.slope f z ^ 2)/6 := by
  rw [logCoeff_eq,p.sum h _ (fun _ => rfl)]
  exact (logCoeff_eq f).symm

end Carried

end DeGregorio.Material

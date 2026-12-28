module
public import DeGregorio.OmittedWork

/-! # Work of a discarded periodic source on one masked ray -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Line


open scoped ContDiff

theorem discarded_bound (f v : ℝ → ℝ) (B b : ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hl : ∀ x y, |deriv f x - deriv f y| ≤ B*|x-y|)
    (h₀ : f 0 = 0) (h₁ : f b = 0) (hs : b ∈ Ioc 0 (2*π))
    (hv : Continuous v) (hn : ∀ r, 0 ≤ v r) (hf' : ∀ r, v r ≤ |f r|)
    (ho : ∀ r, b ≤ r → v r = 0)
    (hi : (∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = 0) ∨
      ∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = |f r|)
    (S W Y P : ℝ) (hs' : |deriv f 0| ≤ S) (hw : 1 ≤ W) (he : 1 ≤ Y)
    (hy : (∫ r in (0:ℝ)..b, min ((deriv f r)^2/|f r|) (4*B)) + 4*S ≤ Y)
    (o q : ℝ → ℝ) (hc : Continuous o) (hper : Function.Periodic o (2*π))
    (hm : ∀ x, |o x| ≤ W) (hd : ∀ x y, |o x-o y| ≤ P*|x-y|)
    (ha : ∀ x y, |x-y| ≤ 1 → |o x-o y| ≤ 4*W*Y*√|x-y|)
    (hq : Continuous q) (hr : Function.Periodic q (2*π))
    (hh : ∀ k : ℤ, AddCircle.fourierCoeffOn two_pi_pos (fun x => (q x : ℂ)) k =
      (if 0 < k then -Complex.I else if k < 0 then Complex.I else 0) *
        AddCircle.fourierCoeffOn two_pi_pos (fun x => (o x : ℂ)) k) :
    let Q := fun x => π*q x
    let F := fun r => v r*((Q r-(∫ t in (0:ℝ)..r, Q t)/r)/r^2)
    IntegrableOn F (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), |F r|) ≤
      (20480*S+416)*W*(Y*(1+log Y)) := by
  have h : Masked f v B b :=
    ⟨⟨hf,hp⟩,⟨hf.differentiable (by simp),hp,hb,hl⟩,h₀,h₁,hs,hv,hn,hf',ho,hi⟩
  have hw' := zero_lt_one.trans_le hw
  have he' := zero_lt_one.trans_le he
  have ht : Flux.Test o (max P W) :=
    ⟨hc,hper,hw'.le.trans (le_max_right _ _),fun x => (hm x).trans (le_max_right _ _),
      fun x y => (hd x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩
  have hh' : Flux.Half o (4*W*Y) := by
    refine ⟨hc,by positivity,fun x => (hm x).trans ?_,ha⟩
    linarith only [hw',le_mul_of_one_le_right hw'.le he]
  have hlim := limit_strain ht hw he hh' hm
  rw [← show (fun x => π*q x) = transform o from funext (Fisher.transform_eq ht hq hr hh)] at hlim
  have hu := h.discard hlim hs' hy
  exact ⟨hu.int,hu.estimate⟩

end DeGregorio.Local

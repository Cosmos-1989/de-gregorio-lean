module
public import DeGregorio.TerminalInterval

/-! # Bounded energy along times approaching an endpoint suffices for extension -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Patch
open Galerkin Sobolev

open scoped ContDiff

theorem continuation (f : ℝ → ℝ) {T B : ℝ} (_hT : 0 < T) :
    let P := (fun (w u : ℝ → ℝ → ℝ) (a b : ℝ) =>
      a < 0 ∧ 0 < b ∧ ContDiff ℝ ∞ (Function.uncurry w) ∧
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Function.Periodic (w t) (2*π)) ∧ (∀ t, Function.Periodic (u t) (2*π)) ∧
      w 0 = f ∧ ∀ t ∈ Ioo a b,
        (∫ x in (0:ℝ)..2*π, u t x) = 0 ∧
        (∀ n : ℤ, AddCircle.fourierCoeffOn two_pi_pos
          (fun x => ((deriv (u t) x : ℝ) : ℂ)) n =
          (if 0 < n then -Complex.I else if n < 0 then Complex.I else 0) *
          AddCircle.fourierCoeffOn two_pi_pos (fun x => (w t x : ℂ)) n) ∧
        ∀ x, deriv (fun s => w s x) t + u t x*deriv (w t) x = deriv (u t) x*w t x)
    (∀ δ > (0:ℝ), ∃ t ∈ Ico 0 T, T-δ < t ∧
      ∃ w u a b, P w u a b ∧ t < b ∧
        ((∫ r in (0:ℝ)..2*π, w t r ^ 2) +
      ∫ r in (0:ℝ)..2*π, deriv (deriv (deriv (w t))) r ^ 2) ≤ B) →
    ∃ w u a b, P w u a b ∧ T < b := by
  intro P h
  obtain ⟨t,ht,he,w,u,a,b,⟨ha,hb,hw,hu,pw,pu,h₀,hp⟩,hr,hB⟩ :=
    h (radius (max B 0)) (radius_pos (le_max_right _ _))
  let p : Patch f := ⟨w,u,a,b,⟨ha,hb⟩,h₀,fun s hs =>
    ⟨hw,hu,pw,pu,Eventually.mono (isOpen_Ioo.mem_nhds hs) fun y hy =>
      (hp y hy).2.1,(hp s hs).2.2⟩,fun s hs => (hp s hs).1⟩
  have hx : square (p.w t) ≤ B := hB
  obtain ⟨q,_,eq,_⟩ := p.extend (a:=t) ⟨ha.trans_le ht.1,hr⟩ ht.1 (hx.trans (le_max_left B 0))
  have v := q.valid 0 q.around
  exact ⟨q.w,q.u,q.left,q.right,
    ⟨q.around.1,q.around.2,v.hw,v.hu,v.pw,v.pu,q.initial,fun s hs =>
      ⟨q.normalized s hs,(q.valid s hs).hilbert,(q.valid s hs).equation⟩⟩,
    by linarith only [he,eq]⟩

end DeGregorio.Patch

module
public import DeGregorio.ZeroSlopes

/-!
# A divided difference with a repeated node

Subtract the cubic vanishing at the three selected zeros and
matching the slope at the middle one. Rolle's theorem applied
three times gives the exact factor six.
-/

@[expose] public section
noncomputable section
open Real Set
open scoped ContDiff
namespace DeGregorio.Fisher

theorem between {f g : ℝ → ℝ} {l r : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hl : f l = 0) (hr : f r = 0) (h : l < r) :
    ∃ t ∈ Ioo l r, g t = 0 :=
  exists_hasDerivAt_eq_zero h (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (hl.trans hr.symm) (fun t _ => hd t)

theorem repeated {f g h k : ℝ → ℝ} {l x r : ℝ} (hx : x ∈ Ioo l r)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (h t) t)
    (hh : ∀ t, HasDerivAt h (k t) t) (hl : f l = 0) (he : f x = 0) (hr : f r = 0)
    (hs : g x = 0) : ∃ t ∈ Ioo l r, k t = 0 := by
  obtain ⟨a,ha,hu⟩ := between hf hl he hx.1
  obtain ⟨b,hb,hv⟩ := between hf he hr hx.2
  obtain ⟨c,hc,hw⟩ := between hg hu hs ha.2
  obtain ⟨d,hd,hz⟩ := between hg hs hv hb.1
  obtain ⟨t,ht,hk⟩ := between hh hw hz (hc.2.trans hd.1)
  exact ⟨t,⟨ha.1.trans (hc.1.trans ht.1),ht.2.trans (hd.2.trans hb.2)⟩,hk⟩

theorem divided_difference {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {l x r : ℝ}
    (hx : x ∈ Ioo l r) (hl : f l = 0) (he : f x = 0) (hr : f r = 0) :
    ∃ t ∈ Ioo l r, deriv f x = deriv (deriv (deriv f)) t * (x-l)*(x-r)/6 := by
  let c := deriv f x / ((x-l)*(x-r))
  let F := fun t => f t - c*((t-l)*(t-x)*(t-r))
  let G := fun t => deriv f t - c*((t-x)*(t-r)+(t-l)*(t-r)+(t-l)*(t-x))
  let H := fun t => deriv (deriv f) t - c*(6*t-2*(l+x+r))
  let K := fun t => deriv (deriv (deriv f)) t - c*6
  obtain ⟨h₁,hg⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨h₂,hh⟩ := contDiff_infty_iff_deriv.mp hg
  have h₃ := (contDiff_infty_iff_deriv.mp hh).1
  have dF (t : ℝ) : HasDerivAt F (G t) t := by
    have dt (u : ℝ) := (hasDerivAt_id' t).sub_const u
    refine ((h₁ t).hasDerivAt.fun_sub
      ((((dt l).fun_mul (dt x)).fun_mul (dt r)).const_mul c)).congr_deriv ?_
    dsimp only [G]
    ring
  have dG (t : ℝ) : HasDerivAt G (H t) t := by
    have dt (u : ℝ) := (hasDerivAt_id' t).sub_const u
    have dp (u v : ℝ) := (dt u).fun_mul (dt v)
    refine ((h₂ t).hasDerivAt.fun_sub
      ((((dp x r).fun_add (dp l r)).fun_add (dp l x)).const_mul c)).congr_deriv ?_
    dsimp only [H]
    ring
  have dH (t : ℝ) : HasDerivAt H (K t) t := by
    refine ((h₃ t).hasDerivAt.fun_sub ((((hasDerivAt_id' t).const_mul 6).sub_const
      (2*(l+x+r))).const_mul c)).congr_deriv ?_
    simp [K]
  have hxl := sub_ne_zero.mpr hx.1.ne'
  have hxr := sub_ne_zero.mpr hx.2.ne
  have hz : G x = 0 := by
    simp only [G,sub_self,zero_mul,mul_zero,zero_add,add_zero,c]
    rw [div_mul_cancel₀ _ (mul_ne_zero hxl hxr),sub_self]
  obtain ⟨t,ht,hk⟩ := repeated hx dF dG dH (by simp [F,hl]) (by simp [F,he])
    (by simp [F,hr]) hz
  refine ⟨t,ht,?_⟩
  rw [sub_eq_zero.mp hk]
  unfold c
  field_simp

end DeGregorio.Fisher

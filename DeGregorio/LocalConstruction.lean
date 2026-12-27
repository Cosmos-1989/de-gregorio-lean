module
public import DeGregorio.LimitEquation
public import DeGregorio.Gluing

/-! # Constructing the smooth solution for every periodic datum -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

def radius (B : ℝ) := lifespan B/2

theorem radius_pos {B : ℝ} (h : 0 ≤ B) : 0 < radius B := half_pos (life_pos h)

theorem radius_lt {B : ℝ} (h : 0 ≤ B) : radius B < lifespan B :=
  half_lt_self (life_pos h)

theorem radius_eq (B : ℝ) : radius B = (992*(1+B))⁻¹ := by
  rw [radius,lifespan,mul_inv,mul_inv]
  ring

theorem AllJets.extend {B : ℝ} {f : SeqField} (h : AllJets (domain B) f)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc' : ∀ t, c t ∈ domain B) :
    Smooth (limit f ∘ c) := by
  have e : ContDiff ℝ ∞ (fun p : Plane => (c p.1,p.2)) :=
    (hc.comp contDiff_fst).prodMk contDiff_snd
  exact h.smooth.comp_contDiff e (fun p => ⟨hc' p.1,mem_univ _⟩)

theorem construct {f : ℝ → ℝ} (hf : SmoothDatum f) {B : ℝ} (hb : square f ≤ B) :
    ∃ w u : Field, Smooth w ∧ Smooth u ∧ Periodic w ∧ Periodic u ∧
      w 0 = f ∧ (∀ t, Hilbert (w t) (dx u t)) ∧
      (∀ t, (∫ x in (0:ℝ)..2*π, u t x) = 0) ∧
      ∀ t, |t| ≤ radius B → ∀ x, material u w t x = dx u t x*w t x := by
  choose w u h using fun n => family n hf hb
  have H : Scheme w u f B := h
  have hn := (square_nonneg f).trans hb
  have hr := radius_pos hn
  obtain ⟨c,hc,hc',he⟩ := clamp hr (radius_lt hn)
  refine ⟨limit w ∘ c,limit u ∘ c,H.all_w.extend hc hc',H.all_u.extend hc hc',
    fun t => H.reg_w.periodic (c t),fun t => H.reg_u.periodic (c t),?_,
    fun t => H.hilbert (hc' t),fun t => H.gauge (hc' t),?_⟩
  · rw [Function.comp_apply,(he 0 (by constructor <;> linarith)).eq_of_nhds]
    exact H.start
  intro t ht x
  have et := he t (abs_le.mp ht)
  have eq : c t = t := et.eq_of_nhds
  have h' : t ∈ domain B := eq ▸ hc' t
  have d : dt (limit w ∘ c) t x = dt (limit w) t x :=
    (show (fun s => limit w (c s) x) =ᶠ[𝓝 t] fun s => limit w s x from
      et.mono fun s hs => congrArg (fun y => limit w y x) hs).deriv_eq
  rw [material,d,H.source h',rhs,dx,dx]
  simp only [Function.comp_apply,eq,sub_add_cancel]

theorem patch {f : ℝ → ℝ} (hf : SmoothDatum f) {B : ℝ} (hb : square f ≤ B) :
    ∃ p : Patch f, p.left = -radius B ∧ p.right = radius B := by
  obtain ⟨w,u,hw,hu,pw,pu,h₀,hh,hg,he⟩ := construct hf hb
  have hr := radius_pos ((square_nonneg f).trans hb)
  exact ⟨⟨w,u,-radius B,radius B,⟨neg_lt_zero.mpr hr,hr⟩,h₀,
    fun t ht => ⟨hw,hu,pw,pu,Eventually.of_forall hh,he t (abs_lt.mpr ht).le⟩,
    fun t _ => hg t⟩,rfl,rfl⟩

end DeGregorio.Galerkin

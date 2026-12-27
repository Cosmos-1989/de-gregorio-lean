module
public import DeGregorio.ProjectedEnergy

/-! # A common two-sided existence time for all Fourier projections -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Galerkin
open Fourier Sobolev Energy

open scoped ContDiff ComplexConjugate

def lifespan (B : ℝ) := (496*(1+B))⁻¹

theorem life_pos {B : ℝ} (h : 0 ≤ B) : 0 < lifespan B := by unfold lifespan; positivity

theorem life_short {B : ℝ} (h : 0 ≤ B) : lifespan B < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith)

theorem life_mem {B t : ℝ} (h : 0 ≤ B) (ht : |t| ≤ lifespan B) : t ∈ Ioo (-1:ℝ) 1 :=
  abs_lt.mp (ht.trans_lt (life_short h))

theorem reciprocal {B a b t : ℝ} (hB : 0 ≤ B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : a ≤ B) (ht : |t| ≤ lifespan B)
    (hd : |(1+b)⁻¹ - (1+a)⁻¹| ≤ 248*|t|) : b ≤ 2*(1+B) := by
  have hv : (1+B)⁻¹ ≤ (1+a)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
  have he : 248*lifespan B = (1+B)⁻¹/2 := by rw [lifespan,mul_inv]; ring
  have h₁ : (2*(1+B))⁻¹ ≤ (1+b)⁻¹ := by
    rw [mul_inv,inv_mul_eq_div]
    linarith only [hv,(abs_le.mp hd).1,ht,he]
  have h₂ := (inv_le_inv₀ (by positivity : 0 < 2*(1+B)) (by positivity : 0 < 1+b)).mp h₁
  linarith

/-- Uniform control and the exact projected equation on the common interval. -/
structure Family (w u : Field) (N : ℕ) (f : ℝ → ℝ) (B : ℝ) : Prop
    extends Approx w u N f (2*(1+B)) where
  start : SmoothDatum f
  size : square f ≤ B
  bound : ∀ t, |t| ≤ lifespan B → square (w t) ≤ 2*(1+B)
  equation : ∀ t, |t| ≤ lifespan B → Projects N 1 (rhs (u t) (w t)) (dt w t)

theorem family (N : ℕ) {f : ℝ → ℝ} {B : ℝ} (hf : SmoothDatum f) (hb : square f ≤ B) :
    ∃ w u, Family w u N f B := by
  have hB := (square_nonneg f).trans hb
  obtain ⟨w,u,h⟩ := approximation f N (show 0 ≤ 2*(1+B) by positivity)
  have hev (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) := h.reciprocal_rate hs
  have estimate (t : ℝ) (ht : |t| ≤ lifespan B) : square (w t) ≤ 2*(1+B) := by
    have e := (convex_Ioo (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f:=fun s => (1+square (w s))⁻¹) (C:=248)
      (fun x hx => by obtain ⟨d,hd,_⟩ := hev x hx; exact hd.differentiableAt)
      (fun x hx => by obtain ⟨d,hd,bd⟩ := hev x hx; rwa [hd.deriv,Real.norm_eq_abs])
      (x:=0) (by constructor <;> norm_num) (life_mem hB ht)
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at e
    exact reciprocal hB (square_nonneg _) (square_nonneg _) ((h.initial_square hf).trans hb) ht e
  refine ⟨w,u,h,hf,hb,estimate,fun t ht => ?_⟩
  obtain ⟨c,_,hc,hp⟩ := h.ode t (life_mem hB ht)
  rwa [hc (estimate t ht)] at hp

end DeGregorio.Galerkin

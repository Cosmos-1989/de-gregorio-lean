module
public import DeGregorio.PeriodicLabels
public import DeGregorio.TipFlow
public import DeGregorio.TipLower

/-! # Periodic assembly of the transported crossing triangles -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

variable {w u X : Field} {T R b B : ℝ} {f v : ℝ → ℝ}

theorem tip_rep {z s ρ : ℝ} (h : Tip v z s ρ) (hp : Function.Periodic v (2*π)) :
    Tip v (rep z) s ρ := by
  obtain ⟨_,n,hn⟩ := (toIcoMod_eq_iff two_pi_pos).mp
    (show toIcoMod two_pi_pos 0 z = rep z from rfl)
  refine ⟨h.pos,h.length,?_⟩
  intro r hr x hx
  have hh : x + n • (2*π)-z = x-rep z := by linarith only [hn]
  have he := h.bound r hr (x+n • (2*π)) (by rwa [hh])
  rwa [(hp.zsmul n) x,hh] at he

def radii (u X : Field) (T b : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  reach b (Flux.slope f z) (contraction u X T z)

theorem make_tips (h : RegularFlow w u X T) (ht : T ≤ 1) (k : Fine R b)
    (p : Carried X T f v) (hf : Profile f B) (hb : 32*B*b ≤ 1)
    (hm : ∀ z, 0 < Flux.slope f z → Modulus u X T z R) :
    Tips v (fun z => rep (X T z)) (Flux.slope f) (radii u X T b f) b := by
  refine ⟨p.final.1.continuous,p.final.2,fun a => (slope_bounds f a).1,
    (rep_injective h).mono ?_,fun _ _ => rep_mem _,fun a ha =>
      reach_le k.pos ha (contraction_le h.time),?_⟩
  · intro a ha
    exact (slope_positive ((slope_bounds f a).1.lt_of_ne (Ne.symm ha))).1
  intro z hz
  obtain ⟨_,he,hd⟩ := slope_positive hz
  refine tip_rep (fine_tip h ht (hm z hz) k hz hf.pos.le hb ?_ (fun y _ => p.law y))
    p.final.2
  intro y _
  have hh := hf.taylor z y
  rwa [hd,he,sub_zero,neg_mul,sub_neg_eq_add] at hh

theorem log_slope {s : ℝ} (hs : 0 < s) : -s ≤ s^2*log (min 1 s) := by
  rcases le_total 1 s with he|he
  · rw [min_eq_left he,log_one,mul_zero]
    linarith
  rw [min_eq_right he]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hl
  have hh := mul_le_mul_of_nonneg_left hl (sq_nonneg s)
  rw [mul_sub,show s^2*s⁻¹ = s by field_simp] at hh
  linarith only [hh,sq_nonneg s]

def allowance (f : ℝ → ℝ) (b : ℝ) :=
  ((2-log b)*(∑' z, Flux.slope f z ^ 2) + ∑' z, Flux.slope f z)/6

def contribution (u X : Field) (T b : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  (coefficient f (debit u X T) z -
    ((2-log b)*Flux.slope f z^2 + Flux.slope f z))/6

theorem contribution_bound (hb : 0 < b) (z : ℝ) :
    contribution u X T b f z ≤ Flux.slope f z ^ 2 / 6 * (log (radii u X T b f z) - 2) := by
  rcases (slope_bounds f z).1.eq_or_lt with hz|hz
  · simp [contribution,coefficient,← hz]
  rw [contribution,coefficient,radii,reach,contraction,log_mul
    (mul_pos hb (lt_min one_pos hz)).ne' (exp_pos _).ne',log_exp,
    log_mul hb.ne' (lt_min one_pos hz).ne']
  linarith only [log_slope hz]

end DeGregorio.Material

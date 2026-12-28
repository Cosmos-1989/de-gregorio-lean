module
public import DeGregorio.BandProfile
public import DeGregorio.FisherTaylor
public import DeGregorio.TubeStatement
public import DeGregorio.Dissipation

/-! # The oriented linear core at every simple zero -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

open scoped ENNReal

variable {f v : ℝ → ℝ} {z r s σ B : ℝ}

theorem simple_label (p : Flux.Profile f B) (hz : f z = 0)
    (hd : deriv f z = σ*s) (ho : Moment.direction σ) (hr : 2*B*r ≤ s) :
    Steep f z r (s/2) σ ∧ Linear f z r (2*s) := by
  have hs {y : ℝ} (hy : |y-z| ≤ r) :
      |f y-σ*s*(y-z)| ≤ s/2*|y-z| := by
    have h := p.taylor z y
    rw [hz,sub_zero,hd] at h
    refine h.trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [hr,mul_le_mul_of_nonneg_left hy p.pos.le]) (abs_nonneg _)
  constructor
  · intro y hy
    have hl := mul_le_mul_of_nonneg_right (hs hy) (abs_nonneg (y-z))
    rw [← abs_mul,mul_assoc (s/2),← sq,sq_abs,abs_le] at hl
    rcases ho with rfl|rfl <;> linarith only [hl.1,hl.2]
  intro y hy
  have hh : 0 ≤ s := (mul_nonneg (mul_pos two_pos p.pos).le
    ((abs_nonneg _).trans hy)).trans hr
  have hl := abs_sub_abs_le_abs_sub (f y) (σ*s*(y-z))
  rw [abs_mul,abs_mul,abs_of_nonneg hh,show |σ| = 1 by rcases ho with rfl|rfl <;> norm_num] at hl
  linarith only [hl,hs hy,mul_nonneg hh (abs_nonneg (y-z))]

theorem finite_energy (hf : SmoothDatum f) : Ray.dissipation f ≠ ⊤ := by
  obtain ⟨_,p⟩ := Flux.profile_of_smooth hf
  obtain ⟨_,t⟩ := Flux.test_of_smooth hf
  exact (p.dissipative t).1

theorem tube_self (hf : SmoothDatum f) (hz : f z = 0) {a K R : ℝ}
    (hg : 0 < s) (ho : Moment.direction σ) (ha : 0 < a) (hb : a ≤ 2*π)
    (hs : Steep f z r s σ) (hd : 4*a ≤ r)
    (hl : Linear f z r B) (hB : B ≤ K) (hk : 1 ≤ K) (hr : 0 < R) :
    Tube.AtZero f f z K R a s σ ∧ Tube.Inner f z K (3*a) := by
  refine ⟨⟨hf.1.continuous,hf.1.continuous,hf.2,finite_energy hf,
    hs.core hf.1.continuous hz hg ho ha hd,hb,zero_le_one.trans hk,hr,
    fun _ _ => .inr ⟨le_rfl,le_rfl⟩⟩,hf,hk,?_⟩
  intro x hx
  rw [mul_comm]
  exact (hl x (hx.trans (by linarith))).trans (mul_le_mul_of_nonneg_right hB (abs_nonneg _))

theorem simple_tube {w u X : Field} {T a K R : ℝ}
    (h : RegularFlow w u X T) (b : Band X T z r)
    (p : Flux.Profile (w 0) B) (hz : w 0 z = 0)
    (hd : deriv (w 0) z = σ*s) (ho : Moment.direction σ) (hs : 0 < s)
    (he : 2*B*r ≤ s) (ha : 0 < a) (hb : a ≤ 2*π) (hc : 8*a ≤ dx X T z*r)
    (hK : 8*s ≤ K) (hk : 1 ≤ K) (hr : 0 < R) :
    Tube.AtZero (w T) (w T) (X T z) K R a (s/8) σ ∧
      Tube.Inner (w T) (X T z) K (3*a) := by
  obtain ⟨h₁,h₂⟩ := simple_label p hz hd ho he
  have h₃ := b.steep h (fun y _ => h.advect y) (by positivity) h₁
  rw [show s/2/4 = s/8 by ring] at h₃
  have h₄ := b.linear h (fun y _ => h.advect y) (by positivity) h₂
  exact tube_self ⟨h.final.hw.space T,h.final.pw T⟩ ((h.zero_iff z).mpr hz)
    (by positivity) ho ha hb h₃ (by linarith only [hc]) h₄ (by linarith only [hK]) hk hr

end DeGregorio.Material

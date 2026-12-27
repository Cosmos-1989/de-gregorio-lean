module
public import DeGregorio.PrimitiveGrowth
public import DeGregorio.PrincipalPieces
public import DeGregorio.PressureMass

/-!
# The two absolute mass bounds at a center

The pressure bound uses the constant bound on the omitted part.
For the three-halves bound we also use the linear bound there and
interpolate at the current radius.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter
namespace DeGregorio.Pieces

variable {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {a b : ι → ℝ} {y U R P : ℝ}

structure Cover (f : ℝ → ℝ) (y U : ℝ) (a b : ι → ℝ) : Prop where
  radius : 0 < y
  size : 0 ≤ U
  sign : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ y ∧ uniform f (a i) (b i)
  bound : ∀ t ∈ Ioo 0 y, |f t| ≤ U ∨ ∃ i, t ∈ Ioo (a i) (b i)

def factor (f : ℝ → ℝ) (R y : ℝ) :=
  4 + 3*exp 1*(1+2*log (1+R*√y))*√(Ray.D (Ray.profile (3/2) f)).toReal

theorem factor_nonneg (f : ℝ → ℝ) (hr : 0 ≤ R) (y : ℝ) : 0 ≤ factor f R y := by
  have hp := log_nonneg (show 1 ≤ 1+R*√y from le_add_of_nonneg_right (by positivity))
  unfold factor
  positivity

theorem factor_mono (f : ℝ → ℝ) (hr : 0 ≤ R) : Monotone (factor f R) := by
  intro s t hst
  unfold factor
  gcongr

theorem primitive_uniform (hf : Continuous f) (hp : ∀ r, |f r| ≤ P) (hr : 0 ≤ R)
    (hb : ∀ r, 0 ≤ r → |f r| ≤ R*r) (s : ℝ) (hs : s ∈ Icc 0 y) :
    |∫ t in (0:ℝ)..s, f t| ≤ factor f R y * (y*√y) := by
  have h0 := hs.1
  have h1 := hs.2
  have h2 := h0.trans h1
  have hn := factor_nonneg f hr y
  rcases h0.eq_or_lt with h0|h0
  · subst s
    simp only [intervalIntegral.integral_same,abs_zero]
    positivity
  exact (Window.primitive_growth f hf hp hr hb h0).2.trans
    (mul_le_mul (factor_mono f hr h1) (by gcongr) (by positivity) hn)

theorem Cover.absolute_growth (h : Cover f y U a b) (hf : Continuous f) (hp : ∀ r, |f r| ≤ P)
    (hr : 0 ≤ R) (hb : ∀ r, 0 ≤ r → |f r| ≤ R*r) :
    (∫ t in (0:ℝ)..y, |f t|) ≤
      (√(U*R) + 2*Fintype.card ι * factor f R y) * (y*√y) := by
  have hu := h.size
  have hy := h.radius
  have he : ∀ t ∈ Ioo 0 y, |f t| ≤ √(U*R*y) ∨ ∃ i, t ∈ Ioo (a i) (b i) := by
    intro t ht
    refine (h.bound t ht).imp_left fun hm => le_sqrt_of_sq_le ?_
    rw [sq,mul_assoc]
    exact mul_le_mul hm ((hb t ht.1.le).trans (mul_le_mul_of_nonneg_left ht.2.le hr))
      (abs_nonneg _) hu
  refine (absolute_mass hf hy.le (sqrt_nonneg _) (primitive_uniform hf hp hr hb)
    a b h.sign he).trans_eq ?_
  rw [sqrt_mul (mul_nonneg hu hr)]
  ring

def pressureFactor (u w : ℝ → ℝ) (x R : ℝ) :=
  |(coeff w 0).re| + 2 + √(2*Pressure.P u x*(1+2*log (1+2*R)))

theorem Cover.pressure_mass {u w : ℝ → ℝ} {x ε : ℝ}
    (h : Cover (fun r => ε*w (x+ε*r)) y U a b)
    (hu : SmoothDatum u) (hw : SmoothDatum w) (hh : Hilbert w (deriv u))
    (hr : 0 < R) (hb : ∀ s, |w s| ≤ |s-x| * R) (he : |ε| = 1) :
    (∫ t in (0:ℝ)..y, |w (x+ε*t)|) ≤
      (U + 2*Fintype.card ι * pressureFactor u w x R) * y := by
  have hc : Continuous (fun r => ε*w (x+ε*r)) := by
    have hc := hw.1.continuous
    fun_prop
  have hs (s : ℝ) (ht : s ∈ Icc 0 y) :
      |∫ r in (0:ℝ)..s, ε*w (x+ε*r)| ≤ y*pressureFactor u w x R := by
    rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (fun v => w (x+v)),mul_zero]
    refine (Trace.signed_mass hu hw hh hr hb _).trans ?_
    rw [abs_mul,he,one_mul,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have hi := absolute_mass hc h.radius.le h.size hs a b h.sign h.bound
  simp only [abs_mul,he,one_mul] at hi
  exact hi.trans_eq (by ring)

end DeGregorio.Pieces

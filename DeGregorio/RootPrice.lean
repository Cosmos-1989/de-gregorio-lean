module
public import DeGregorio.SimpleStrain
public import DeGregorio.SeventhPrice

/-! # Absorbing the positive flux without a lower bound for the slopes -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow

/-- Parameters independent of the individual zero. A single upper
level R is used over the compact interval. -/
structure Setup (w u X : Field) (T B C R a S K Y : ℝ) : Prop where
  flow : RegularFlow w u X T
  short : Short w T
  scale : Scale C R a
  large : 8192*C ≤ R
  init : Flux.Profile (w 0) B
  seed : 2*B*a ≤ 1
  strain : ∀ z, w 0 z = 0 → 2*dx u 0 z^2 ≤ a*C
  slopes : ∀ z, w 0 z = 0 → |deriv (w 0) z| ≤ S
  slope_one : 1 ≤ S
  slope_price : 8*S ≤ K
  test : testConstant C * L R^3 ≤ K
  cost : K ≤ Y
  power : K^2*R^2 ≤ Y^5
  upper : ∀ t ∈ Icc 0 T, ∀ z, w 0 z = 0 → dx u t (X t z) ≤ 48*R
  modulus : ∀ z, w 0 z = 0 → Modulus u X T z R

variable {w u X : Field} {T B C R a S K Y P : ℝ}

theorem expands (h : RegularFlow w u X T) (ht : Short w T)
    {z : ℝ} (hq : 2 < dx u T (X T z)) : Expansion w u X T z := by
  refine ⟨h,ht,?_⟩
  intro t hs
  have hc := h.final.hu.space_smooth.along h.final.smooth z
  exact (((h.upper z).restrict hs.1 le_rfl).past_one hs.2 hc
    ((sub_le_self _ hs.1).trans ht.1) hq).le

def spend (f : ℝ → ℝ) := Fisher.mass f ^ 3 + (Ray.dissipation f).toReal

theorem spend_nonneg (f : ℝ → ℝ) : 0 ≤ spend f :=
  add_nonneg (pow_nonneg (Fisher.mass_ge f |>.trans' zero_le_one) _) ENNReal.toReal_nonneg

namespace Setup
variable (h : Setup w u X T B C R a S K Y)
include h

theorem k_one : 1 ≤ K := by linarith [h.slope_price,h.slope_one]

theorem shrink {t : ℝ} (ht : t ∈ Icc 0 T) : Setup w u X t B C R a S K Y :=
  ⟨h.flow.shrink ht,h.short.shrink ht.2,h.scale,h.large,h.init,h.seed,h.strain,
    h.slopes,h.slope_one,h.slope_price,h.test,h.cost,h.power,
    fun s hs => h.upper s (Icc_subset_Icc_right ht.2 hs),
    fun z hz => (h.modulus z hz).shrink ht.2⟩

theorem price (hp : 1 ≤ P) {z : ℝ} (hz : w 0 z = 0) :
    P * |deriv (w 0) z| * max (dx u T (X T z)) 0 ≤
      fee P S * Y + spend (w T) := by
  have hs := h.slopes z hz
  refine strain_price hp h.slope_one (abs_nonneg _) hs (Fisher.mass_ge _)
    ENNReal.toReal_nonneg h.k_one h.cost h.scale.level h.power
    (h.upper T (right_mem_Icc.mpr h.flow.time) z hz) ?_
  intro hl hm hk
  have hq : 2 < dx u T (X T z) := by linarith [h.k_one]
  exact simple_strain (expands h.flow h.short hq) h.scale (h.modulus z hz)
    (h.upper T (right_mem_Icc.mpr h.flow.time) z hz) (h.strain z hz) hz h.init
    h.seed rfl hl ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans h.slope_price)
    h.k_one h.large h.test hm hk

theorem sum_price (hp : 1 ≤ P) :
    let f := fun z => max (dx u T (X T z)) 0 * Flux.slope (w 0) z ^ 2
    Summable f ∧ P * (∑' z, f z) ≤ (fee P S * Y + spend (w T)) * (B*(2*π)) := by
  intro f
  let A := fee P S * Y + spend (w T)
  have ha : 0 ≤ A := add_nonneg (mul_nonneg (fee_pos hp h.slope_one).le
    (zero_le_one.trans (h.k_one.trans h.cost))) (spend_nonneg _)
  have hn (z : ℝ) : 0 ≤ f z := mul_nonneg (le_max_right _ _) (sq_nonneg _)
  have hc (z : ℝ) : P * f z ≤ A * Flux.slope (w 0) z := by
    rcases (Flux.slope_bounds (w 0) z).1.eq_or_lt with he|he
    · simp [f,← he]
    obtain ⟨_,hz,hd⟩ := Flux.slope_positive he
    have hh := h.price hp hz
    rw [hd,abs_neg,abs_of_pos he] at hh
    unfold f
    unfold A
    linarith only [mul_le_mul_of_nonneg_right hh he.le]
  have hs := h.init.slopes.1.mul_left A
  have hu := Summable.of_nonneg_of_le hn
    (fun z => (le_mul_of_one_le_left (hn z) hp).trans (hc z)) hs
  refine ⟨hu,?_⟩
  have he := (hu.mul_left P).tsum_le_tsum hc hs
  simp only [tsum_mul_left] at he
  exact he.trans (mul_le_mul_of_nonneg_left h.init.slopes.2 ha)

end Setup
end DeGregorio.Material

module
public import DeGregorio.BoostScale
public import DeGregorio.BandHolder

/-! # The improved strain estimate from the physical Fisher level -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Moment


variable {f q : ℝ → ℝ} {z c K₀ K₁ W S R V : ℝ} {n : ℕ}

theorem improved (a : Available f R) (g : LevelBounds f c S K₀ K₁)
    (hz : f z = 0) (hc : Pieces.AtRoot f z W n)
    (hr : level f c K₀ K₁ ≤ R) (hv : level f c K₀ K₁ ≤ V) (he : signal f z V)
    (hq : SmoothDatum q) (hh : Hilbert f q) (x : ℝ) (hx : |x-z| ≤ 1/4) :
    |q x-q z| ≤ intensity W S n * L R^2 * speed R V |x-z| + 16/R := by
  have hl := zero_lt_one.trans_le (g.one.trans hr)
  have hn := zero_lt_one.trans_le (g.one.trans hv)
  have hL : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg (g.one.trans hr))
  have hh' := zero_lt_one.trans_le hL
  have hW := zero_lt_one.trans_le (amplitude_one W n)
  have hs := g.data.S_nonneg
  have hb : budget f (curvature f) c ≤ R :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 4*S)).trans (g.available.trans hr)
  have hu := three_halves g.data.smooth hc g.one hr hv he (fun y =>
    (g.data.linear hz y).1.trans (mul_le_mul_of_nonneg_left g.available (abs_nonneg _)))
  have hm := three_quarters g.data hb hl hz (by positivity) hu
  exact (hm.modulus (by positivity) g.data.smooth hq hh a.square (g.one.trans hr)
    rfl hx).trans (add_le_add (boost_factor (g.one.trans hr) (g.one.trans hv) hs) le_rfl)

def Improved (u X : Field) (T z R C : ℝ) (V : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 T, ∀ x, |x-X t z| ≤ 1/4 →
    |dx u t x-dx u t (X t z)| ≤ C * L R^2 * speed R (V t) |x-X t z| + 16/R

theorem Improved.shrink {u X : Field} {T z R C t : ℝ} {V : ℝ → ℝ}
    (h : Improved u X T z R C V) (ht : t ≤ T) : Improved u X t z R C V :=
  fun s hs => h s (Icc_subset_Icc_right ht hs)

theorem along_flow {w u X : Field} {T z R : ℝ} {V : ℝ → ℝ}
    (e : Spread w u X T z R) (hz : w 0 z = 0) (hc : w 0 c = 0)
    (hk : exp 1 ≤ K₀) (hb : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
    (hr : running (current w X c K₀ K₁) T ≤ R) (cover : Covered w X T z W n)
    (hv : ∀ t ∈ Icc 0 T, current w X c K₀ K₁ t ≤ V t)
    (he : ∀ t ∈ Icc 0 T, signal (w t) (X t z) (V t)) :
    Improved u X T z R (intensity W (supNorm (deriv (w 0))) n) V := by
  intro t ht
  have h := e.flow.holds t ht
  exact improved (e.funds t ht) (e.flow.uniform_levels hc hk hb t ht)
    (((e.flow.shrink ht).zero_iff _).mpr hz) (cover t ht)
    ((running_dominates (e.flow.current_cont hc hk K₁) ht).trans hr) (hv t ht) (he t ht)
    ⟨h.hu.space_smooth.space _,h.pu.space _⟩ h.strain.self_of_nhds

end DeGregorio.Boost

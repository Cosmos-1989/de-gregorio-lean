module
public import DeGregorio.SmallScale
public import DeGregorio.FirstContact

/-! # Closing the two bootstrap inequalities using only endpoint strain -/

@[expose] public section
noncomputable section
open Set Real
namespace DeGregorio.Flat

def K (w : Field) := threshold (Fourier.mean (w 0))

def Endpoints (w u X : Field) (a b T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, 2 * K w ≤ dx u t (X t a) ∧ 2 * K w ≤ dx u t (X t b)

theorem Window.strict {w u X : Field} {a b T C M A : ℝ} (h : Window w u X a b T)
    (hi : Initial w u a b C) (hb : FlatBounds w a b M)
    (hs : SmallScale (K w) C M A (b-a))
    (he : 2 * K w ≤ dx u T (X T a) ∧ 2 * K w ≤ dx u T (X T b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    3 * K w / 2 < dx u T (X T x) ∧ |w T (X T x)| < 1 := by
  have hv (y : ℝ) (hy : y ∈ Icc a b) :=
    (h.improved hi hb.nonneg hy (hb.value y hy)).trans hs.transported
  have hk : 1 ≤ K w := threshold_bound _
  have hp : 0 < 2 * K w := by linarith
  have hu := (h.height_bound hi hb hv (height_anti hp he.1) (height_anti hp he.2) hx
    ).trans_lt hs.height_gap
  exact ⟨lt_of_not_ge fun hn => hu.not_ge (height_anti (h.strain_pos hx) hn),
    (hv x hx).trans_lt (by norm_num)⟩

def margin (w u X : Field) : Field := fun t x =>
  min (dx u t (X t x) - K w) (1 - |w t (X t x)|)

theorem propagate {w u X : Field} {a b T C M : ℝ} (h : RegularFlow w u X T)
    (ht : T ≤ horizon (Fourier.mean (w 0))) (hab : a < b) (hl : b - a ≤ 1)
    (hi : Initial w u a b C) (hb : FlatBounds w a b M)
    (hs : SmallScale (K w) C M (firstBound (dx u 0)) (b-a))
    (he : Endpoints w u X a b T) : Window w u X a b T := by
  have hk : 1 ≤ K w := threshold_bound _
  have hc : Continuous (Function.uncurry (margin w u X)) :=
    ((ContDiff.continuous (h.final.hu.space_smooth.in_labels h.final.smooth)).sub
      (continuous_const (y := K w))).min
      ((continuous_const (y := (1 : ℝ))).sub
        (ContDiff.continuous (h.final.hw.in_labels h.final.smooth)).abs)
  have h₀ (x : ℝ) (hx : x ∈ Icc a b) : 0 < margin w u X 0 x := by
    have ha := (he 0 (left_mem_Icc.mpr h.time)).1
    rw [h.first.initial] at ha
    rw [margin, h.first.initial]
    exact lt_min (sub_pos.mpr (initial_bound (q := dx u 0) h.first.u_data.derivative hk ha
      hs.gradient hx)) (sub_pos.mpr ((hb.value x hx).trans_lt hs.initial))
  have h₁ := first_contact (f := margin w u X) hc h₀ (fun t hT hh x hx => by
    have hn : Window w u X a b t :=
      ⟨h.shrink hT, hab, hl, hT.2.trans ht,
        fun s h' y hy => sub_nonneg.mp (le_min_iff.mp (hh s h' y hy)).1,
        fun s h' y hy => sub_nonneg.mp (le_min_iff.mp (hh s h' y hy)).2⟩
    obtain ⟨hq,hw⟩ := hn.strict hi hb hs (he t hT) hx
    exact lt_min (sub_pos.mpr (by linarith only [hk,hq])) (sub_pos.mpr hw))
  exact ⟨h,hab,hl,ht,
    fun t h' x hx => sub_nonneg.mp (le_min_iff.mp (h₁ t h' x hx).le).1,
    fun t h' x hx => sub_nonneg.mp (le_min_iff.mp (h₁ t h' x hx).le).2⟩

end DeGregorio.Flat

module
public import DeGregorio.SoftPair

/-! # Integrating two boundary layers on one sign interval -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


variable {f : ℝ → ℝ} {a b H c B S W Y r s : ℝ}

theorem edge_integral (hf : Continuous f) (hab : a < b) (hr : 0 ≤ r)
    (hh : 0 ≤ H) (hp : ∀ x ∈ Ioo a b, 0 < f x →
      (x ≤ a+r ∨ b-r ≤ x) ∧ f x ≤ H) :
    (∫ x in a..b, f x) ≤ 2*r*H := by
  by_cases hn : b-a ≤ 2*r
  · have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
      (hf.intervalIntegrable (μ:=volume) a b) (intervalIntegrable_const (c:=H)) (fun x hx =>
        (le_or_gt (f x) 0).elim (fun g => g.trans hh) (fun g => (hp x hx g).2))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn hh)
  have ha : a ≤ a+r := by linarith only [hr]
  have hb : b-r ≤ b := by linarith only [hr]
  have hm : a+r ≤ b-r := by linarith only [hn]
  have hi (x y : ℝ) (hl : a ≤ x) (hu : y ≤ b) (hd : x ≤ y) :
      (∫ t in x..y, f t) ≤ (y-x)*H := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hd
      (hf.intervalIntegrable (μ:=volume) x y) (intervalIntegrable_const (c:=H)) (fun t ht =>
        (le_or_gt (f t) 0).elim (fun g => g.trans hh)
          (fun g => (hp t ⟨hl.trans_lt ht.1,ht.2.trans_le hu⟩ g).2))
    rwa [intervalIntegral.integral_const,smul_eq_mul] at h
  have hg : (∫ t in a+r..b-r, f t) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hm
      (hf.intervalIntegrable (μ:=volume) _ _) (intervalIntegrable_const (c:=(0:ℝ))) (by
        intro x hx
        by_contra! hg
        exact (hp x ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩ hg).1.elim
          (not_le.mpr hx.1) (not_le.mpr hx.2))
    simpa using h
  have h := hf.intervalIntegrable (μ:=volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h a (a+r)) (h _ b),
    ← intervalIntegral.integral_add_adjacent_intervals (h (a+r) (b-r)) (h _ b)]
  linarith only [hi _ _ le_rfl (hm.trans hb) ha,hi _ _ (ha.trans hm) le_rfl hb,hg]

theorem hit_arc (h : Control f B c S) (p : SignArc f a b) (hw : 0 ≤ W)
    (hu : budget f B c + 4*S ≤ Y) (hs : |s| ≤ r) :
    (∫ x in a..b, hit W f s x) ≤ arcPrice f B a b * (2*r^2 * min (Y*r) W) := by
  have hr := (abs_nonneg _).trans hs
  have ht := h.price_nonneg p
  have hy : 0 ≤ Y := (add_nonneg h.nonneg (mul_nonneg (by norm_num) h.S_nonneg)).trans hu
  have he : 0 ≤ min (Y*r) W := le_min (by positivity) hw
  refine (edge_integral (hit_cont h.smooth.1.continuous W s) p.length hr
    (show 0 ≤ r*arcPrice f B a b * min (Y*r) W by positivity) ?_).trans_eq (by ring)
  intro x hx hg
  have hb := boundary h p hx (r:=r) (y:=x+s) hg (by rwa [add_sub_cancel_left])
  refine ⟨hb.1,(clipped_le _ _ _).trans (mul_le_mul hb.2.1
    (min_le_min ?_ le_rfl) (le_min (abs_nonneg _) hw) (by positivity))⟩
  exact hb.2.2.trans ((mul_le_mul_of_nonneg_left hu hr).trans_eq (mul_comm _ _))

end DeGregorio.Crossing

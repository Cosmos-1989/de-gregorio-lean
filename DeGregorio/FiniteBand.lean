module
public import DeGregorio.RowBalance

/-!
# Compact bands of positive separations

Clamping the separation below the lower boundary extends the
integrands continuously to the entire parameter plane. On the band
all formulas keep their original weights.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace DeGregorio.Flux

def band (p n : ℝ → ℝ) (a b : ℝ) := ∫ r in a..b, row p n r / r^4

def net (p n A D u : ℝ → ℝ) (a b : ℝ) :=
  (∫ r in a..b, source p n A D u r) + edge p n u a / a^4 - edge p n u b / b^4

theorem clamp_eq {a b : ℝ} (hab : a ≤ b) (F : ℝ → ℝ) :
    (∫ r in a..b, F (max a r)) = ∫ r in a..b, F r := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun _ hr => congrArg F (max_eq_right hr.1)

theorem clamp_integrable {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (h : Continuous (fun r => F (max a r))) : IntervalIntegrable F volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact h.continuousOn.congr (fun r hr => congrArg F (max_eq_right hr.1).symm)

theorem clamp_cont {X : Type*} [TopologicalSpace X] {a b : ℝ} (hab : a ≤ b)
    {F : X → ℝ → ℝ} (h : Continuous (fun z : X × ℝ => F z.1 (max a z.2))) :
    Continuous (fun x => ∫ r in a..b, F x r) := by
  have he : (fun x => ∫ r in a..b, F x (max a r)) =
      (fun x => ∫ r in a..b, F x r) := funext fun _ => clamp_eq hab _
  rw [← he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x r => F x (max a r)) h a b

theorem band_cont {X : Type*} [TopologicalSpace X] {p n : X → ℝ → ℝ}
    (hp : Joint p) (hn : Joint n) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun z => band (p z) (n z) a b) := by
  apply clamp_cont hab (F := fun z r => row (p z) (n z) r / r^4)
  have ht : Continuous (fun z : X × ℝ => z.1) := continuous_fst
  have hr : Continuous (fun z : X × ℝ => max a z.2) := continuous_const.max continuous_snd
  exact ((hp.shift ht).row_cont (hn.shift ht) hr).div (hr.pow 4)
    (fun z => pow_ne_zero _ (ha.trans_le (le_max_left _ _)).ne')

theorem net_cont {X : Type*} [TopologicalSpace X] {p n A D u : X → ℝ → ℝ}
    (hp : Joint p) (hn : Joint n) (hA : Joint A) (hD : Joint D) (hu : Joint u)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Continuous (fun z => net (p z) (n z) (A z) (D z) (u z) a b) := by
  have ht : Continuous (fun z : X × ℝ => z.1) := continuous_fst
  have hm := clamp_cont hab (F := fun z => source (p z) (n z) (A z) (D z) (u z))
    (source_cont (hp.shift ht) (hn.shift ht) (hA.shift ht) (hD.shift ht) (hu.shift ht)
      (continuous_const.max continuous_snd) (fun _ => ha.trans_le (le_max_left _ _)))
  exact (hm.add ((hp.edge_cont hn hu continuous_const).div_const _)).sub
    ((hp.edge_cont hn hu continuous_const).div_const _)

namespace Densities
variable {p n u : Field} (h : Densities p n u)
include h

theorem integrated_rate (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ r in a..b, rowRate p n t r / r^4) =
    net (p t) (n t) (adv u p t) (adv u n t) (u t) a b := by
  have ht : Continuous (fun _ : ℝ => t) := continuous_const
  have hr : Continuous (fun r : ℝ => max a r) := continuous_const.max continuous_id
  have hr' (z : ℝ) : 0 < max a z := ha.trans_le (le_max_left _ _)
  have hs := clamp_integrable hab
    (F := source (p t) (n t) (adv u p t) (adv u n t) (u t))
    (source_cont ((sm_joint h.first).shift ht) ((sm_joint h.second).shift ht)
      ((adv_joint h.vel h.first).shift ht) ((adv_joint h.vel h.second).shift ht)
      ((sm_joint h.vel).shift ht) hr hr')
  have hd := clamp_integrable hab (F := fun r => rowRate p n t r / r^4)
    ((h.rate_cont.comp (ht.prodMk hr)).div (hr.pow 4) (fun z => pow_ne_zero _ (hr' z).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z => edge (p t) (n t) (u t) z / z^4)
    (fun z hz => h.weighted_rate t (ha.trans_le ((uIcc_of_le hab ▸ hz : z ∈ Icc a b).1)))
    (hs.sub hd)
  rw [intervalIntegral.integral_sub hs hd] at he
  unfold net
  linarith only [he]

theorem band_deriv (t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    HasDerivAt (fun s => band (p s) (n s) a b)
      (net (p t) (n t) (adv u p t) (adv u n t) (u t) a b) t := by
  have ht : Continuous (fun z : ℝ × ℝ => z.1) := continuous_fst
  have hr : Continuous (fun z : ℝ × ℝ => max a z.2) := continuous_const.max continuous_snd
  have he (z : ℝ × ℝ) : (max a z.2)^4 ≠ 0 := pow_ne_zero _ (ha.trans_le (le_max_left _ _)).ne'
  have hd := differentiate_interval hab
    (f := fun s r => row (p s) (n s) (max a r) / (max a r)^4)
    (g := fun s r => rowRate p n s (max a r) / (max a r)^4)
    ((((sm_joint h.first).shift ht).row_cont ((sm_joint h.second).shift ht) hr).div₀ (hr.pow 4) he)
    ((h.rate_cont.comp (ht.prodMk hr)).div₀ (hr.pow 4) he)
    (fun s r => (row_time h.first h.second s (max a r)).div_const _) t
  have heq : (fun s => ∫ r in a..b, row (p s) (n s) (max a r) / (max a r)^4) =
      (fun s => band (p s) (n s) a b) :=
    funext fun s => clamp_eq hab (fun r => row (p s) (n s) r / r^4)
  rw [heq,clamp_eq hab (fun r => rowRate p n t r / r^4), h.integrated_rate t ha hab] at hd
  exact hd

theorem band_change (s t : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    band (p t) (n t) a b - band (p s) (n s) a b =
      ∫ v in s..t, net (p v) (n v) (adv u p v) (adv u n v) (u v) a b := by
  have hc := net_cont (sm_joint h.first) (sm_joint h.second)
    (adv_joint h.vel h.first) (adv_joint h.vel h.second) (sm_joint h.vel) ha hab
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => h.band_deriv v ha hab) (hc.intervalIntegrable _ _)).symm

end Densities
end DeGregorio.Flux

module
public import DeGregorio.HardyRadius

/-! # Hardy estimates in terms of the instantaneous level -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Fisher
open Hardy

open scoped ContDiff

theorem hardy_endpoint {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {B b : ℝ} (hB : 0 < B)
    (hl : ∀ x y, |deriv f x-deriv f y| ≤ B*|x-y|) (hz : f 0 = 0)
    (hb : 0 < b) (he : f b = 0) :
    let s := |deriv f 0|
    IntervalIntegrable (fun t => |f t| / t^2) volume (s/B) b ∧
    (∫ t in (s/B)..b, |f t| / t^2) ≤ (∫ t in (0:ℝ)..b, min (density f t) (4*B)) + 4*s := by
  have h : Flux.Profile f B := ⟨hf.differentiable (by simp),hp,hB,hl⟩
  exact Hardy.endpoint ⟨hf,hp⟩ h hz hb (start_le h hz hb he)

theorem LevelBounds.hardy {f : ℝ → ℝ} {c S K₀ K₁ z : ℝ} (h : LevelBounds f c S K₀ K₁)
    (hz : f z = 0) :
    let k := radius (K₀+norm3 f) |deriv f z|
    IntegrableOn (fun x => |f (z+x)| / x^2) {x | k < |x|} ∧
    max |Moment.value f z| (∫ x in {x | k < |x|}, |f (z+x)| / x^2) ≤
      (7 + 2*S^2 + 68*S)*level f c K₀ K₁ := by
  have hl := log_norm3 h.base f
  have hh := add_pos_of_pos_of_nonneg ((exp_pos _).trans_le h.base) (norm3_nonneg f)
  have hb := norm_power (f:=f) h.base
  have hp := h.data.profile
  obtain ⟨ha,hd,he⟩ := radius_properties hh hp.pos hb.1 (abs_nonneg (deriv f z))
  obtain ⟨hi,hu⟩ := line h.data.smooth hp hz h.data.root ha hd (fun t => abs_eq_zero.mp (he t))
  refine ⟨hi,hu.trans ?_⟩
  have hs := h.data.slopes z hz
  have hy := h.mass_log
  have he' := radius_log (abs_nonneg (deriv f z)) hl hh (curvature_ge f) hb.2
  have hs' := h.data.S_nonneg
  have hy' : log (K₀+norm3 f) ≤ level f c K₀ K₁ := by linarith only [hy,mass_ge f]
  have hh' := mul_le_mul hs hy' (zero_le_one.trans hl) hs'
  have hn := (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) h.one)
  linarith only [he',hh',hn,h.lower,h.one,hs',hl,hy]

theorem hardy_absolute {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) {c S K₀ K₁ : ℝ} (hc : f c = 0)
    (hs : ∀ z, f z = 0 → |deriv f z| ≤ S)
    (hk : exp 1 ≤ K₀) (ht : coefficient f c S ≤ K₁) {z : ℝ} (hz : f z = 0) :
    let k := min 1 |deriv f z| / (K₀+norm3 f)^4
    let A := fun x => |f (z+x)| / x^2
    let B := fun a : ℝ => (∫ x in {x | a < |x|}, Real.sign x * f (z+x) / x^2) -
      2*deriv f z*log (1/a)
    IntegrableOn A {x | k < |x|} ∧ ∃ v : ℝ, Tendsto B (𝓝[>] 0) (𝓝 v) ∧
      max |v| (∫ x in {x | k < |x|}, A x) ≤ (7 + 2*S^2 + 68*S)*level f c K₀ K₁ := by
  have h : LevelBounds f c S K₀ K₁ := ⟨⟨⟨hf,hp⟩,norm_profile ⟨hf,hp⟩,hc,hs⟩,hk,ht⟩
  exact ⟨(h.hardy hz).1,Moment.value f z,Moment.value_limit ⟨hf,hp⟩ z,(h.hardy hz).2⟩

end DeGregorio.Fisher

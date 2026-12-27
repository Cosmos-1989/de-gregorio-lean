module
public import DeGregorio.CorrelationODE

/-!
# A first-order identity for both symmetrized logarithmic kernels

The two orientations of the logarithmic singularity give a sum H
and a difference B. The current below is differentiated only for
positive displacements. The cancellation at zero will be checked
separately.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

structure System (α c : ℝ) (H B : ℝ → ℝ) : Prop where
  first : ∀ h : ℝ, 0 < h → HasDerivAt H (α*B h + 2*c*primitive h) h
  second : ∀ h : ℝ, 0 < h → HasDerivAt B (α*H h) h
  int : IntegrableOn H (Ioi 0)
  zero : B 0 = 0
  near : Tendsto B (𝓝[>] 0) (𝓝 0)
  mild : Tendsto (fun h => H h * h) (𝓝[>] 0) (𝓝 0)
  farH : Tendsto H atTop (𝓝 0)
  farB : Tendsto B atTop (𝓝 0)

def current (α c : ℝ) (H B F G : ℝ → ℝ) (h : ℝ) :=
  H h * corr G F h + α * (B h * corr F F h) - 2*c * (primitive h * loss F h)

theorem primitive_bound {h : ℝ} (hh : 0 < h) : |primitive h| ≤ h⁻¹ := by
  have hs := self_le_sinh_iff.mpr (half_pos hh).le
  have hm : h ≤ 2*sinh (h/2) := by linarith
  rw [primitive,abs_of_pos (inv_pos.mpr (hh.trans_le hm))]
  exact one_div_le_one_div_of_le hh hm |>.trans_eq (one_div _) |>.trans'
    (inv_eq_one_div _).le

theorem small_times_bounded {α : Type*} {f g : α → ℝ} {l : Filter α}
    (hf : Tendsto f l (𝓝 0)) (hg : ∃ M : ℝ, ∀ a, |g a| ≤ M) :
    Tendsto (fun x => f x * g x) l (𝓝 0) := by
  obtain ⟨M,hM⟩ := hg
  refine squeeze_zero_norm (a := fun x => |f x| * M) (fun x => ?_) (by simpa using hf.abs.mul_const M)
  rw [norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)

namespace Signal
variable {F G : ℝ → ℝ} (s : Signal F G)
include s

theorem loss_bounded : ∃ M : ℝ, ∀ a, |loss F a| ≤ M := by
  obtain ⟨M,hM⟩ := s.profile.corr_bound s.profile
  exact ⟨M+M, fun a => (abs_sub _ _).trans (add_le_add (hM 0) (hM a))⟩

theorem primitive_loss_zero :
    Tendsto (fun h => primitive h * loss F h) (𝓝[>] 0) (𝓝 0) := by
  let L := (∫ t, G t^2) / 2
  have ht : Tendsto (fun h : ℝ => h*L) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_id.mul continuous_const :
      Continuous (fun h : ℝ => h*L)).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  have hp : 0 < h := hh
  rw [norm_eq_abs,abs_mul]
  refine (mul_le_mul (primitive_bound hp) (s.loss_order h) (abs_nonneg _)
    (inv_pos.mpr hp).le).trans_eq ?_
  unfold L
  field_simp

theorem kernel_cross_zero {H : ℝ → ℝ}
    (hm : Tendsto (fun h => H h * h) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => H h * corr G F h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM⟩ := s.cross_order
  have ht : Tendsto (fun h => |H h * h| * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using hm.abs.mul_const M
  apply squeeze_zero_norm' _ ht
  refine Eventually.of_forall fun h => ?_
  rw [norm_eq_abs,abs_mul,abs_mul,mul_right_comm (|H h|),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hM h) (abs_nonneg _)

end Signal

namespace System
variable {α c : ℝ} {H B F G : ℝ → ℝ} (p : System α c H B) (s : Signal F G)
include p s

theorem current_deriv {X : ℝ → ℝ} (x : Decay X) (hx : ∀ t, X t = G t + α*F t)
    {h : ℝ} (hh : 0 < h) : HasDerivAt (current α c H B F G)
      (H h * corr X X h + c * byShift F h) h := by
  have hc := s.profile.corr_deriv s.profile s.derivative s.equation h
  refine ((((p.first h hh).fun_mul (s.loss_second h)).fun_add
    (((p.second h hh).fun_mul hc).const_mul α)).fun_sub
    (((primitive_deriv hh.ne').fun_mul (s.loss_deriv h)).const_mul (2*c))).congr_deriv ?_
  rw [s.corr_drive x hx, s.cross_odd, byShift, shift_corr s.profile,loss]
  ring

theorem current_far : Tendsto (current α c H B F G) atTop (𝓝 0) := by
  have ht := ((small_times_bounded p.farH (s.derivative.corr_bound s.profile)).add
    ((small_times_bounded p.farB (s.profile.corr_bound s.profile)).const_mul α)).sub
    ((small_times_bounded primitive_top s.loss_bounded).const_mul (2*c))
  simpa only [mul_zero,add_zero,sub_zero] using! ht

theorem current_zero : current α c H B F G 0 = 0 := by
  simp [current,p.zero,s.cross_zero,loss]

theorem current_near : ContinuousWithinAt (current α c H B F G) (Ici 0) 0 := by
  have ht := ((s.kernel_cross_zero p.mild).add
    ((small_times_bounded p.near (s.profile.corr_bound s.profile)).const_mul α)).sub
    (s.primitive_loss_zero.const_mul (2*c))
  have hI : Ici (0 : ℝ) = insert 0 (Ioi 0) := by ext x; simp [le_iff_eq_or_lt,eq_comm]
  rw [hI,continuousWithinAt_insert_self,ContinuousWithinAt,p.current_zero s]
  simpa only [mul_zero,add_zero,sub_zero] using! ht

end System
end DeGregorio.Ray

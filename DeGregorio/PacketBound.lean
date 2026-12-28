module
public import DeGregorio.PacketRate

/-! # Cancellation of the apparent singularity uniformly in material time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


theorem work_bounded {f U : ℝ → ℝ} {P B r : ℝ} (hr : 0 < r)
    (hf : |f r| ≤ P*r) (hp : 0 ≤ P) (hu : Flux.Profile U B) (hz : U 0 = 0) :
    |work f U r| ≤ P*B := by
  have hs : |deriv U r*r-U r| ≤ B*r^2 := by
    simpa only [hz,zero_sub,mul_neg,neg_neg,abs_neg,abs_of_pos hr] using hu.taylor r 0
  rw [work,← mul_div_cancel_right₀ (deriv U r) hr.ne', ← sub_div,
    div_mul_div_comm, abs_div, abs_mul, abs_of_pos (by positivity : 0 < r^2*r)]
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul hf hs (abs_nonneg _) (mul_nonneg hp hr.le)).trans_eq (by ring)

namespace Cycle

variable {w u X : Field} {ε a T t r : ℝ} {E : Set ℝ}
    (p : Cycle (w 0) E a) (h : RegularFlow w u X T) (he : Moment.direction ε)

variable (i : p.Index)
local notation "v" => p.arm w X ε i
local notation "φ" => path ε X (i:ℝ)
local notation "J" => stretch ε X (i:ℝ)
local notation "U" => speed ε u X (i:ℝ)
include h he

theorem growth {P : ℝ} (hb : ∀ x, |dx w T x| ≤ P) (hr : 0 < r) :
    |v T r| ≤ P*r := by
  obtain ⟨_,hp⟩ := Flux.profile_of_smooth h.profile_final
  have ha := (p.realize (Transport.closed h)).assigned hp he i
  have hz : w T (X T i) = 0 :=
    ((h.zero_iff _).mpr (endpoint_zero (p.kept i).1))
  have wh := Flux.lip_of_deriv (h.profile_final.1.differentiable (by simp)) hb (X T i + ε*r) (X T i)
  rw [abs_of_nonneg (show 0 ≤ v T r from ha.positive r)]
  refine (ha.upper r).trans ?_
  change |ε*w T (X T i+ε*r)| ≤ _
  rw [hz,sub_zero,add_sub_cancel_left,abs_mul,show |ε|=1 by
    rcases he with rfl|rfl <;> norm_num,one_mul,abs_of_pos hr] at wh
  rw [abs_mul,show |ε|=1 by rcases he with rfl|rfl <;> norm_num,one_mul]
  exact wh

omit p i in
theorem speed_profile {B : ℝ} (hb : 0 < B) (hc : ∀ x, |dx (dx u) T x| ≤ B) (z : ℝ) :
    Flux.Profile (speed ε u X z T) B := by
  have hu : SmoothDatum (u T) := ⟨h.final.hu.space T,h.final.pu T⟩
  have hh := speed_smooth h he z
  refine ⟨hh.1.differentiable (by simp),hh.2,hb,?_⟩
  intro x y
  unfold speed
  rw [relative_deriv he hu,relative_deriv he hu]
  refine (Flux.lip_of_deriv (hu.derivative.1.differentiable (by simp)) hc _ _).trans_eq ?_
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,show |ε|=1 by
    rcases he with rfl|rfl <;> norm_num,one_mul]

theorem uniform_influx :
    ∃ C, ∀ t ∈ Icc 0 T, ∀ r ∈ Ioc 0 (2*π), ‖influx (v t) (U t) (φ t) (J t) r‖ ≤ C := by
  obtain ⟨P,hp,hP⟩ := Flux.strip_sup h.final.hw.space_smooth h.final.pw.space 0 T
  obtain ⟨B,hb,hB⟩ := Flux.strip_sup h.final.hu.space_smooth.space_smooth h.final.pu.space.space 0 T
  have hj : Continuous (Function.uncurry (stretch ε X i)) :=
    (show Continuous (Function.uncurry (dx X)) from h.final.smooth.space_smooth.continuous).comp
      (continuous_fst.prodMk (continuous_const.add (continuous_const.mul continuous_snd)))
  have hk : IsCompact (Icc (0:ℝ) T ×ˢ Icc 0 (2*π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn hj.continuousOn
  refine ⟨2 * (P*(B+1)) * M, fun t ht r hr => ?_⟩
  have hh := h.shrink ht
  have hs := Icc_subset_uIcc ht
  have hu := speed_profile hh he (by positivity : 0 < B+1)
    (fun x => (hB t hs x).trans (le_add_of_nonneg_right zero_le_one)) i
  have hl := (p.reparam hh he i).width hr.1
  have hv := work_bounded hl (p.growth hh he i (hP t hs) hl) hp hu (relative_zero _ _)
  rw [influx,norm_mul,norm_mul,norm_eq_abs,norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
    (hm (t,r) ⟨ht,Ioc_subset_Icc_self hr⟩) (norm_nonneg _) (by positivity)

end Cycle
end DeGregorio.Local

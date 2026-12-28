module
public import DeGregorio.PushForward
public import DeGregorio.SmoothCutoff

/-! # A smooth gap and a single rising segment at a degenerate label -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux

open scoped ContDiff

def wrap (z x : ℝ) := toIcoMod two_pi_pos (z-π) x

theorem wrap_info (z x : ℝ) :
    |wrap z x-z| ≤ π ∧ ∃ n : ℤ, x = wrap z x + n • (2*π) := by
  obtain ⟨⟨h,h'⟩,hn⟩ := (toIcoMod_eq_iff two_pi_pos).mp
    (show toIcoMod two_pi_pos (z-π) x = wrap z x from rfl)
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hn⟩

theorem wrap_eq {z x : ℝ} (h : |x-z| < π) : wrap z x = x := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  exact (toIcoMod_eq_self two_pi_pos).mpr ⟨by linarith,by linarith⟩

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def cut (z l x : ℝ) := bump ((x-z)/l)
def keep (z l x : ℝ) := 1-cut z (4*l) x

def raw (f : ℝ → ℝ) (z l x : ℝ) :=
  f x * keep z l x + (x-z) * cut z l x

def insertAt (f : ℝ → ℝ) (z l x : ℝ) := raw f z l (wrap z x)

variable {z l x : ℝ} {f : ℝ → ℝ}

theorem cut_mem (z l x : ℝ) : cut z l x ∈ Icc (0:ℝ) 1 :=
  ⟨bump.nonneg,bump.le_one⟩

theorem keep_mem (z l x : ℝ) : keep z l x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (cut_mem _ _ _).2, sub_le_self _ (cut_mem _ _ _).1⟩

theorem cut_one (hl : 0 < l) (hx : |x-z| ≤ l) : cut z l x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_eq_abs,abs_div,abs_of_pos hl]
  exact (div_le_one hl).mpr hx

theorem cut_zero (hl : 0 < l) (hx : 2*l ≤ |x-z|) : cut z l x = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right,norm_eq_abs,abs_div,abs_of_pos hl]
  exact (le_div_iff₀ hl).mpr hx

theorem raw_edge (hl : 0 < l) (hx : 8*l ≤ |x-z|) : raw f z l x = f x := by
  simp [raw,keep,cut_zero hl (show 2*l ≤ |x-z| by linarith),
    cut_zero (by positivity : 0 < 4*l) (show 2*(4*l) ≤ |x-z| by linarith)]

theorem raw_near (hl : 0 < l) (hx : |x-z| ≤ 4*l) :
    raw f z l x = (x-z) * cut z l x := by
  simp [raw,keep,cut_one (by positivity : 0 < 4*l) hx]

theorem cut_smooth (z l : ℝ) : ContDiff ℝ ∞ (cut z l) :=
  bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem raw_smooth (hf : SmoothDatum f) (z l : ℝ) : ContDiff ℝ ∞ (raw f z l) :=
  (hf.1.mul (contDiff_const.sub (cut_smooth z (4*l)))).add
    ((contDiff_id.sub contDiff_const).mul (cut_smooth z l))

theorem insert_periodic (f : ℝ → ℝ) (z l : ℝ) :
    Function.Periodic (insertAt f z l) (2*π) := by
  intro x
  rw [insertAt,insertAt,wrap,wrap,toIcoMod_add_right]

structure Gap (f : ℝ → ℝ) (z l : ℝ) : Prop where
  data : SmoothDatum f
  zero : f z = 0
  horizontal : deriv f z = 0
  pos : 0 < l
  small : 8*l ≤ 1
  isolated : ∀ x, |x-z| ≤ 32*l → f x = 0 → x = z

namespace Gap
variable (g : Gap f z l)
include g

theorem shrink {r : ℝ} (hr : 0 < r) (hs : r ≤ l) : Gap f z r :=
  ⟨g.data,g.zero,g.horizontal,hr,by linarith only [hs,g.small],
    fun x hx => g.isolated x (by linarith)⟩

theorem chart (hx : |x-z| < 4) : insertAt f z l x = raw f z l x := by
  by_cases he : wrap z x = x
  · rw [insertAt,he]
  obtain ⟨_,n,hn⟩ := wrap_info z x
  have hp : 1 ≤ |wrap z x-z| := by
    by_contra! h
    have hn' : n ≠ 0 := by
      intro hh
      rw [hh,zero_smul,add_zero] at hn
      exact he hn.symm
    have ha : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn'
    have hb := abs_sub_le x z (wrap z x)
    rw [abs_sub_comm z,show x-wrap z x = n • (2*π) by linarith only [hn],
      zsmul_eq_mul,abs_mul,abs_of_pos two_pi_pos] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right ha two_pi_pos.le,h,hx,pi_gt_three]
  have hu : π ≤ |x-z| := le_of_not_gt (fun ht => he (wrap_eq ht))
  rw [insertAt,raw_edge g.pos (g.small.trans hp),
    raw_edge g.pos (show 8*l ≤ |x-z| by linarith only [g.small,hu,pi_gt_three])]
  exact ((g.data.2.zsmul n) _).symm.trans (congrArg f hn.symm)

theorem in_chart (hx : |x-z| < 4) : insertAt f z l =ᶠ[𝓝 x] raw f z l := by
  filter_upwards [(isOpen_lt (continuous_id.sub (continuous_const (y:=z))).abs
    (continuous_const (y:=(4:ℝ)))).mem_nhds hx] with y hy
  exact g.chart hy

theorem smooth : SmoothDatum (insertAt f z l) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,insert_periodic f z l⟩
  obtain ⟨ha,n,hn⟩ := wrap_info z x
  have hi : |x-n • (2*π)-z| < 4 := by
    rw [hn,add_sub_cancel_right]
    exact ha.trans_lt pi_lt_four
  have hc : ContDiff ℝ ∞ (fun y : ℝ => raw f z l (y-n • (2*π))) :=
    (raw_smooth g.data z l).comp (contDiff_id.sub contDiff_const)
  apply hc.contDiffAt.congr_of_eventuallyEq
  have hv : Continuous (fun y : ℝ => y-n • (2*π)) := continuous_id.sub continuous_const
  filter_upwards [(hv.tendsto x).eventually (g.in_chart hi)] with y hy
  exact (((insert_periodic f z l).zsmul n).sub_eq y).symm.trans hy

theorem inside (hx : |x-z| ≤ 4*l) : insertAt f z l x = (x-z) * cut z l x := by
  rw [g.chart (by linarith only [hx,g.small]),raw_near g.pos hx]

theorem center (hx : |x-z| ≤ l) : insertAt f z l x = x-z := by
  rw [g.inside (by linarith only [hx,g.pos]),cut_one g.pos hx,mul_one]

theorem outside (hx : 8*l ≤ |x-z|) (hh : |x-z| < 4) : insertAt f z l x = f x := by
  rw [g.chart hh,raw_edge g.pos hx]

end Gap
end DeGregorio.Material

module
public import DeGregorio.ShellSigns
public import DeGregorio.HardyTurns
public import DeGregorio.CenterMass

/-! # Local and periodic masses on the two physical rays -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

def arm (w : ℝ → ℝ) (z ε t : ℝ) := w (z+ε*t)
def size (f : ℝ → ℝ) := mass (fun t => |f t|)
def tested (f g : ℝ → ℝ) (t : ℝ) := mass (neg f) t + mass (pos g) t

theorem linear {f : ℝ → ℝ} {R t : ℝ} (hf : Continuous f)
    (ht : 0 ≤ t) (hb : ∀ s ∈ Icc 0 t, |f s| ≤ R*t) :
    size f t ≤ R*t^2 := by
  have hu := intervalIntegral.integral_mono_on ht (hf.abs.intervalIntegrable (μ:=volume) 0 t)
    intervalIntegrable_const hb
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hu
  exact hu.trans_eq (by ring)

theorem periodic_size {f : ℝ → ℝ} {t : ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (ht : 1 < t) :
    size f t ≤ 2*Fisher.mass f*t := by
  let k := ⌈t⌉₊
  have hk : t ≤ (k:ℝ) := Nat.le_ceil t
  have hl : t ≤ k*(2*π) :=
    hk.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [pi_gt_three]))
  have hi : (k:ℝ) ≤ 2*t := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t)]
  have hu := intervalIntegral.integral_mono_interval (a:=(0:ℝ)) le_rfl
    (show 0 ≤ t by linarith) hl (Eventually.of_forall (fun s => abs_nonneg (f s)))
    (hf.abs.intervalIntegrable (μ:=volume) _ _)
  have hd : Function.Periodic (fun s => |f s|) (2*π) := fun s => congrArg abs (hp s)
  have he := hd.intervalIntegral_add_zsmul_eq (k:ℤ) 0 (fun x y => hf.abs.intervalIntegrable x y)
  simp only [zsmul_eq_mul,Int.cast_natCast,zero_add] at he
  refine hu.trans (he.le.trans ?_)
  have hm : 0 ≤ ∫ x in (0:ℝ)..2*π, |f x| :=
    intervalIntegral.integral_nonneg two_pi_pos.le (fun _ _ => abs_nonneg _)
  unfold Fisher.mass
  linarith only [ht,mul_le_mul_of_nonneg_right hi hm]

theorem arm_cont {w : ℝ → ℝ} (hw : Continuous w) (z ε : ℝ) : Continuous (arm w z ε) :=
  hw.comp (continuous_const.add (continuous_const.mul continuous_id))

theorem arm_large {w : ℝ → ℝ} {ε t : ℝ} (hw : SmoothDatum w) (he : Moment.direction ε)
    (z : ℝ) (ht : 1 < t) :
    size (arm w z ε) t ≤ 2*Fisher.mass w*t := by
  have hh := Moment.oriented_data he hw z
  have hu := periodic_size hh.1.continuous hh.2 ht
  rw [Hardy.mass_eq hw he z] at hu
  have hp : |ε| = 1 := by rcases he with rfl|rfl <;> simp
  simpa only [size,arm,Moment.oriented,abs_mul,hp,one_mul] using hu

theorem arm_linear {w : ℝ → ℝ} {ε t z R : ℝ} (hw : Continuous w) (he : |ε| = 1)
    (ht : 0 ≤ t) (hr : 0 ≤ R) (hb : ∀ x, |x-z| ≤ t → |w x| ≤ |x-z| * R) :
    size (arm w z ε) t ≤ R*t^2 := by
  apply linear (arm_cont hw _ _) ht
  intro s hs
  have hd : |z+ε*s-z| ≤ t := by
    rw [add_sub_cancel_left,abs_mul,he,one_mul,abs_of_nonneg hs.1]
    exact hs.2
  exact (hb _ hd).trans ((mul_le_mul_of_nonneg_right hd hr).trans_eq (mul_comm _ _))

end DeGregorio.Shell

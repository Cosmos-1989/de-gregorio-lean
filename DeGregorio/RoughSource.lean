module
public import DeGregorio.ShellTrial

/-! # The sixteen-fifteenths bound for the physical same-sign source -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flow


def activeSource (w X : Field) (z : ℝ) := Shell.source w (Shell.location X z)
def roughSize (R : ℝ) := R^(16/15:ℝ) * L R^18

namespace Seed

def roughConstant {f : ℝ → ℝ} {z U : ℝ} {p : Plan f U} (d : Seed p z) (W : ℝ) (n : ℕ) :=
  48*d.weight W n^2*d.allowance

theorem rough_nonneg {f : ℝ → ℝ} {z U : ℝ} {p : Plan f U} (d : Seed p z) (W : ℝ) (n : ℕ) :
    0 ≤ d.roughConstant W n :=
  mul_nonneg (by positivity) (zero_le_one.trans d.allowance_one)

variable {w u X : Field} {U z R T t : ℝ} {p : Plan (w 0) U}
    (d : Seed p z) (h : Stage w u X T U R) (e : Spread w u X T z R)
    (hr : d.threshold ≤ R)
variable {W : ℝ} {n : ℕ} (cover : Covered w X T z W n)
include hr h e cover

theorem rough :
    IntervalIntegrable (activeSource w X z) volume 0 T ∧
    (∫ s in (0:ℝ)..T, activeSource w X z s) ≤ d.roughConstant W n * roughSize R := by
  obtain ⟨v,a⟩ := d.witness h e hr
  have tr := d.trial h e hr a cover le_rfl
  have ts (t) (ht : t ∈ Icc 0 T) := d.rough_at h e hr a (W:=W) (n:=n) le_rfl ht
  have hb := d.paid hr h e
  have hp : 1 ≤ R := by linarith only [e.level]
  have hx := base_one hp
  have hn (t) (ht : t ∈ Icc 0 T) : 0 < base R^135/along X (dx u) z t :=
    div_pos (pow_pos (zero_lt_one.trans_le hx) _) (tr.curve.positive _ ht)
  have hc : ContinuousOn (fun t => base R^135/along X (dx u) z t) (Icc 0 T) :=
    continuousOn_const.div tr.curve.continuous (fun _ ht => (tr.curve.positive _ ht).ne')
  have hd := d.auxiliary e hr a
  refine ⟨tr.integrable hc hn ts,(tr.rough hx hb.one hb.start hb.first hb.masses hd ts).trans_eq ?_⟩
  rw [show base R^144 = R^(16/15:ℝ) by rw [base_pow hp]; norm_num]
  unfold budget roughSize roughConstant
  ring

end Seed
end DeGregorio.Material

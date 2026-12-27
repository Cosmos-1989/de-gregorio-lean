module
public import DeGregorio.WindowBand

/-!
# The transform of a compact density on the positive ray

The transform on the line is unnormalized. A factor $1/\pi$ will
be inserted at the point where it represents the strain.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

def transform (f : ℝ → ℝ) (x : ℝ) := limUnder atTop (fun b => band f b x)

structure Compact (f : ℝ → ℝ) (R L : ℝ) : Prop extends Regular f L where
  pos : 0 < R
  left : ∀ x, x ≤ 0 → f x = 0
  right : ∀ x, R ≤ x → f x = 0

namespace Compact
variable {f : ℝ → ℝ} {R L : ℝ} (h : Compact f R L)
include h

theorem outside {s : Set ℝ} (hs : Ioc 0 R ⊆ s) (g : ℝ → ℝ) (z : ℝ) (hz : z ∉ s) :
    f z * g z = 0 := by
  rcases le_or_gt z 0 with hl|hl
  · rw [h.left _ hl,zero_mul]
  rw [h.right _ (le_of_not_ge fun hr => hz (hs ⟨hl,hr⟩)),zero_mul]

theorem enlarge {l b : ℝ} (hl : l ≤ 0) (hb : R ≤ b) (g : ℝ → ℝ) :
    (∫ z in l..b, f z * g z) = ∫ z in (0:ℝ)..R, f z * g z := by
  rw [intervalIntegral.integral_of_le (hl.trans (h.pos.le.trans hb)),
    intervalIntegral.integral_of_le h.pos.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero (h.outside (Ioc_subset_Ioc hl hb) g),
    setIntegral_eq_integral_of_forall_compl_eq_zero (h.outside Subset.rfl g)]

theorem window_eq {x b a : ℝ} (hb : |x|+R ≤ b) (ha : 0 < a) (hab : a ≤ b) :
    window f 0 R a x = band f b x - band f a x := by
  rw [← h.toRegular.window_band ha hab]
  exact (h.enlarge (by linarith [le_abs_self x,h.pos])
    (by linarith [neg_le_abs x]) (fun z => pole a (x-z))).symm

theorem at_radius {x b : ℝ} (hb : |x|+R ≤ b) : transform f x = band f b x := by
  have hp : 0 < b := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (abs_nonneg x) h.pos) hb
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop b] with c hc
  have he := h.window_eq (hb.trans hc) hp hc
  rw [h.window_eq hb hp le_rfl,sub_self] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem cont_transform : Continuous (transform f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let b := |x|+R+1
  have hb : |x|+R < b := lt_add_one _
  have hp := (add_pos_of_nonneg_of_pos (abs_nonneg x) h.pos).trans hb
  rw [ContinuousAt,h.at_radius hb.le]
  apply ((h.toRegular.band_cont hp.le).tendsto x).congr'
  filter_upwards [((continuous_id.abs.add continuous_const).continuousAt
    (x := x)).eventually (gt_mem_nhds hb)] with y hy
  exact (h.at_radius (le_of_lt hy)).symm

theorem window_limit (x : ℝ) :
    Tendsto (fun a => window f 0 R a x) (𝓝[>] 0) (𝓝 (transform f x)) := by
  have hb := add_pos_of_nonneg_of_pos (abs_nonneg x) h.pos
  have he := (h.toRegular.band_small x).const_sub (transform f x)
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [Ioc_mem_nhdsGT hb] with a ha
  rw [h.at_radius (x := x) le_rfl,h.window_eq (x := x) le_rfl ha.1 ha.2]

end Compact
end DeGregorio.Line

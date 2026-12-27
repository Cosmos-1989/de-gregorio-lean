module
public import DeGregorio.CompactTransform
public import DeGregorio.IteratedPV

/-! # The integral of the compact transform and its logarithmic kernel -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Line

theorem Regular.small_integral {f : ℝ → ℝ} {L : ℝ} (h : Regular f L) (x y : ℝ) :
    Tendsto (fun a => ∫ u in x..y, band f a u) (𝓝[>] 0) (𝓝 0) := by
  have he := ((tendsto_id.mono_left
    (nhdsWithin_le_nhds (a := 0) (s := Ioi (0:ℝ)))).const_mul (2*L)).mul_const |y-x|
  rw [mul_zero,zero_mul] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (f := band f a) (fun u _ => h.band_bound u (mem_Ioi.mp ha).le)

namespace Compact
variable {f : ℝ → ℝ} {R L : ℝ} (h : Compact f R L)
include h

theorem potential {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in (0:ℝ)..x, transform f u) = pot f 0 R x - pot f 0 R 0 := by
  have ht := (h.toRegular.small_integral 0 x).const_sub (∫ u in (0:ℝ)..x, transform f u)
  rw [sub_zero] at ht
  refine tendsto_nhds_unique (ht.congr' ?_) (pot_difference h.cont h.pos.le hx)
  filter_upwards [Ioc_mem_nhdsGT h.pos] with a ha
  rw [← intervalIntegral.integral_sub (h.cont_transform.intervalIntegrable _ _)
    ((h.toRegular.band_cont ha.1.le).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hx]
  intro u hu
  have hR : R ≤ |u|+R := le_add_of_nonneg_left (abs_nonneg u)
  dsimp only
  rw [h.at_radius (x := u) le_rfl,h.window_eq (x := u) le_rfl ha.1 (ha.2.trans hR)]

theorem ray_rep (g : ℝ → ℝ) :
    (∫ z in Ioi (0:ℝ), f z * g z) = ∫ z in (0:ℝ)..R, f z * g z := by
  rw [intervalIntegral.integral_of_le h.pos.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero (h.outside Ioc_subset_Ioi_self g),
    setIntegral_eq_integral_of_forall_compl_eq_zero (h.outside Subset.rfl g)]

theorem ray_int {g : ℝ → ℝ} (hi : IntervalIntegrable (fun z => f z * g z) volume 0 R) :
    IntegrableOn (fun z => f z * g z) (Ioi 0) := by
  have he : Function.support (fun z => f z * g z) ⊆ Ioc 0 R :=
    fun z hz => by_contra fun hn => hz (h.outside Subset.rfl g z hn)
  exact ((integrableOn_iff_integrable_of_support_subset he).mp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le h.pos.le).mp hi)).integrableOn

theorem hilbert_pv (x : ℝ) : Ray.IsPV (fun z => f z * (x-z)⁻¹) x (transform f x) := by
  let S := fun a => {z : ℝ | a < |z-x|}
  have hs (a : ℝ) : MeasurableSet (S a) :=
    measurableSet_lt measurable_const (continuous_id.sub continuous_const).abs.measurable
  have he (a : ℝ) : (S a).indicator (fun z => f z * (x-z)⁻¹) =
      fun z => f z * pole a (x-z) := by
    funext z
    simp only [S,indicator,mem_ofPred_eq,pole,abs_sub_comm x z,mul_ite,mul_zero]
  constructor
  · filter_upwards [self_mem_nhdsWithin] with a ha
    change IntegrableOn _ (Ioi 0 ∩ S a)
    rw [inter_comm, ← integrableOn_indicator_iff (hs a).nullMeasurableSet,he]
    exact h.ray_int (g := fun z => pole a (x-z)) (window_int h.cont ha x)
  apply (h.window_limit x).congr'
  filter_upwards with a
  change window _ _ _ _ _ = ∫ z in Ioi 0 ∩ S a, f z * (x-z)⁻¹
  rw [← setIntegral_indicator (hs a),he,h.ray_rep (fun z => pole a (x-z))]
  rfl

end Compact
end DeGregorio.Line

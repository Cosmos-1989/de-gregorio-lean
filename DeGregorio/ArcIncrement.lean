module
public import DeGregorio.TransportCut

/-!
# The finite part under the material change of variables

The logarithm of the ratio of the physical width to the label
width gives the logarithm of the Jacobian. There is one such term
for each end of the arc.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.RegularFlow
open Fisher Flow

variable {w u X : Field} {T l r : ℝ} (h : RegularFlow w u X T)
include h

theorem forward_ratio (a : ℝ) :
    Tendsto (fun t => log ((X T (a+t)-X T a)/((a+t)-a))) (𝓝[>] 0) (𝓝 (logJac X T a)) := by
  apply ((h.final.smooth.space_deriv T a).tendsto_slope_zero_right.log
    (h.jac_pos a).ne').congr
  intro t
  rw [smul_eq_mul,add_sub_cancel_left,div_eq_mul_inv,mul_comm]

theorem backward_ratio (a : ℝ) :
    Tendsto (fun t => log ((X T a-X T (a-t))/(a-(a-t)))) (𝓝[>] 0) (𝓝 (logJac X T a)) := by
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [neg_zero] using h₀.neg
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact neg_lt_zero.mpr ht
  apply (((h.final.smooth.space_deriv T a).tendsto_slope_zero_left.comp hn).log
    (h.jac_pos a).ne').congr
  intro t
  dsimp only [Function.comp_def]
  rw [smul_eq_mul,inv_neg,neg_mul,← mul_neg,neg_sub,sub_sub_cancel,sub_eq_add_neg a t,
    div_eq_mul_inv,mul_comm]

theorem arc_increment (a : SignArc (w 0) l r) :
    part (w T) (X T l) (X T r) - part (w 0) l r =
      (∫ v in l..r, bulk w X T v) +
      |deriv (w 0) l| * logJac X T l + |deriv (w 0) r| * logJac X T r := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx := ht.const_add l
  have hy := ht.const_sub r
  rw [add_zero] at hx
  rw [sub_zero] at hy
  have he : ∀ᶠ t in 𝓝[>] 0, l+t ∈ Ioo l r ∧ r-t ∈ Ioo l r := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr a.length)] with t hh
    exact ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,
      ⟨by linarith [hh.2],by linarith [hh.1]⟩⟩
  have hi := a.cut_limit (norm_profile h.profile_initial) hx hy he
  have hc := (h.final.smooth.space T).continuous
  have hj := (h.arc_iff.mpr a).cut_limit (norm_profile h.profile_final)
    ((hc.tendsto l).comp hx) ((hc.tendsto r).comp hy) (he.mono fun _ hv =>
      ⟨⟨h.increasing hv.1.1,h.increasing hv.1.2⟩,⟨h.increasing hv.2.1,h.increasing hv.2.2⟩⟩)
  have hv := trim_limit (h.bulk_cont.intervalIntegrable l r) hx hy (he.mono fun _ hp => by
    rw [uIcc_of_le a.length.le]
    exact ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)
  have hb := ((h.boundary_cont.tendsto r).comp hy).sub ((h.boundary_cont.tendsto l).comp hx)
  have h₁ : boundary w X T r = 0 := by simp [boundary,a.right]
  have h₂ : boundary w X T l = 0 := by simp [boundary,a.left]
  have hm := (((hb.add hv).add ((h.forward_ratio l).const_mul |deriv (w 0) l|)).add
    ((h.backward_ratio r).const_mul |deriv (w 0) r|))
  rw [h₁,h₂,sub_zero,zero_add] at hm
  apply tendsto_nhds_unique (hj.sub hi)
  apply hm.congr'
  filter_upwards [he] with t ht'
  exact (h.cut_change a ht'.1 ht'.2).symm

end DeGregorio.RegularFlow

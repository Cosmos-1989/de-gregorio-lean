module
public import DeGregorio.FisherCut

/-! # Passage to both endpoints and recovery of the symmetric prescription -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio

theorem Fisher.trim_limit {ι : Type*} {p : Filter ι} {F : ℝ → ℝ} {l r : ℝ}
    (hi : IntervalIntegrable F volume l r) {x y : ι → ℝ}
    (hx : Tendsto x p (𝓝 l)) (hy : Tendsto y p (𝓝 r))
    (he : ∀ᶠ i in p, x i ∈ uIcc l r ∧ y i ∈ uIcc l r) :
    Tendsto (fun i => ∫ s in x i..y i, F s) p (𝓝 (∫ s in l..r, F s)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hl := (hc l left_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx,he.mono fun _ h => h.1⟩)
  have hr := (hc r right_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hy,he.mono fun _ h => h.2⟩)
  have ht := hr.sub hl
  simp only [Function.comp_def,intervalIntegral.integral_same,sub_zero] at ht
  apply ht.congr'
  filter_upwards [he] with i h
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc h.1))
    (hi.mono_set (uIcc_subset_uIcc h.1 h.2))).symm

namespace SignArc
open Fisher
variable {f : ℝ → ℝ} {B l r : ℝ} (a : SignArc f l r) (h : Flux.Profile f B)
include a h

theorem cut_limit {ι : Type*} {p : Filter ι} {x y : ι → ℝ}
    (hx : Tendsto x p (𝓝 l)) (hy : Tendsto y p (𝓝 r))
    (he : ∀ᶠ i in p, x i ∈ Ioo l r ∧ y i ∈ Ioo l r) :
    Tendsto (fun i => cut f l r (x i) (y i)) p (𝓝 (part f l r)) := by
  have hi := trim_limit (a.remainder_int h) hx hy (he.mono fun i hi => by
    rw [uIcc_of_le a.length.le]
    exact ⟨Ioo_subset_Icc_self hi.1,Ioo_subset_Icc_self hi.2⟩)
  have hn := (sub_pos.mpr a.length).ne'
  have hl := ((hy.sub_const l).log hn).const_mul |deriv f l|
  have hr := ((hx.const_sub r).log hn).const_mul |deriv f r|
  rw [part,add_mul,← add_assoc]
  apply ((hi.add hl).add hr).congr'
  filter_upwards [he] with i hv
  exact (a.cut_eq h hv.1 hv.2).symm

theorem fisher_limit :
    Tendsto (fun η => (∫ x in (l+η)..(r-η), density f x) -
      (|deriv f l|+|deriv f r|)*log (1/η)) (𝓝[>] 0) (𝓝 (part f l r)) := by
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hx := ht.const_add l
  have hy := ht.const_sub r
  rw [add_zero] at hx
  rw [sub_zero] at hy
  refine (a.cut_limit h hx hy ?_).congr' ?_
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr a.length)] with η hη
    exact ⟨⟨by linarith [hη.1],by linarith [hη.2]⟩,⟨by linarith [hη.2],by linarith [hη.1]⟩⟩
  filter_upwards with η
  rw [cut,add_sub_cancel_left,sub_sub_cancel,one_div,log_inv]
  ring

end SignArc
end DeGregorio

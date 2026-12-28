module
public import DeGregorio.SavingScale

/-! # Passing from the instantaneous level to its running maximum -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


namespace ControlsAtTop

variable {ρ F G : ℝ → ℝ} {T : ℝ}

theorem add (hf : ControlsAtTop ρ T F) (hg : ControlsAtTop ρ T G) :
    ControlsAtTop ρ T (fun t => F t + G t) := by
  obtain ⟨A,C,ha,hc,hf⟩ := hf
  obtain ⟨B,D,hb,hd,hg⟩ := hg
  refine ⟨max A B,C+D,ha.trans (le_max_left _ _),add_nonneg hc hd,fun t ht hr => ?_⟩
  rw [add_mul]
  exact add_le_add (hf t ht ((le_max_left ..).trans hr)) (hg t ht ((le_max_right ..).trans hr))

theorem scale (hf : ControlsAtTop ρ T F) {B : ℝ} (hb : 0 ≤ B) :
    ControlsAtTop ρ T (fun t => B * F t) := by
  obtain ⟨A,C,ha,hc,hf⟩ := hf
  exact ⟨A,B*C,ha,mul_nonneg hb hc,fun t ht hr =>
    (mul_le_mul_of_nonneg_left (hf t ht hr) hb).trans_eq (mul_assoc _ _ _).symm⟩

theorem mono (hf : ControlsAtTop ρ T F) (hg : ∀ t ∈ Ico 0 T, G t ≤ F t) :
    ControlsAtTop ρ T G := by
  obtain ⟨A,C,ha,hc,hf⟩ := hf
  exact ⟨A,C,ha,hc,fun t ht hr => (hg t ht).trans (hf t ht hr)⟩

end ControlsAtTop

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "R" => scaleAt w X c K₀ K₁

include b

theorem constant (v : ℝ) : ControlsAtTop R T (fun _ => v) := by
  refine ⟨1024,|v|,le_rfl,abs_nonneg _,fun t ht _ => ?_⟩
  exact (le_abs_self v).trans (le_mul_of_one_le_right (abs_nonneg _) (charged b ht))

theorem peak (ht : t ∈ Ico 0 T) (hr : exp 1 < R t) :
    ∃ s ∈ Icc 0 t, R s = R t ∧ current w X c K₀ K₁ s = R t := by
  obtain ⟨hc,_,hm⟩ := b.compact_interval ht
  obtain ⟨s,hs,hh⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.1) hc
  have hv : current w X c K₀ K₁ s = R t := by
    apply le_antisymm (running_dominates hc hs)
    rcases le_total (exp 1) (current w X c K₀ K₁ s) with he|he
    · exact max_le he (csSup_le ⟨_,mem_image_of_mem _ hs⟩ (by
        rintro _ ⟨v,hv,rfl⟩; exact hh hv))
    have h : R t ≤ exp 1 := max_le le_rfl (csSup_le ⟨_,mem_image_of_mem _ hs⟩ (by
      rintro _ ⟨v,hv,rfl⟩; exact (hh hv).trans he))
    exact (hr.not_ge h).elim
  have hd := (b.current_le ⟨hs.1,hs.2.trans_lt ht.2⟩).2
  exact ⟨s,hs,le_antisymm (hm hs (right_mem_Icc.mpr ht.1) hs.2) (hv.ge.trans hd),hv⟩

theorem save (hh : ControlsAtTop R T (current w X c K₀ K₁)) : Saved R T := by
  obtain ⟨A,B,_,hb,h⟩ := hh
  refine ⟨max (exp 1+1) A,B,100,hb,by norm_num,fun t ht hr => ?_⟩
  obtain ⟨s,hs,he,hv⟩ := peak b ht (by linarith only [(le_max_left ..).trans hr])
  have hh := h s ⟨hs.1,hs.2.trans_lt ht.2⟩ (((le_max_right ..).trans hr).trans he.ge)
  rw [hv,charge,he] at hh
  have hd := (cumulative b ht).2.2 s hs
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ hd) hb)
  rw [show (100:ℝ) = ↑(100:ℕ) by norm_num, Real.rpow_natCast]
  exact le_add_of_nonneg_left zero_le_one

end DeGregorio.Closure

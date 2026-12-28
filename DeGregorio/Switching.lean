module
public import DeGregorio.DyadicRadius

/-! # A finite schedule with possibly simultaneous updates -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material


variable {T : ℝ} {i : ℝ → ℕ} {F : ℕ → ℝ → ℝ}

theorem scheduled_integral (ht : 0 ≤ T) (hi : MonotoneOn i (Icc 0 T))
    (hf : ∀ n, IntervalIntegrable (F n) volume 0 T) :
    IntervalIntegrable (fun t => F (i t) t) volume 0 T := by
  let A (n : ℕ) := {t ∈ Icc 0 T | i t = n}
  have ha (n : ℕ) : MeasurableSet (A n) := by
    refine Set.OrdConnected.measurableSet (ordConnected_def.mpr ?_)
    intro x hx y hy t ht'
    have hu := Icc_subset_Icc hx.1.1 hy.1.2 ht'
    exact ⟨hu,le_antisymm ((hi hu hy.1 ht'.2).trans_eq hy.2)
      (hx.2.symm.trans_le (hi hx.1 hu ht'.1))⟩
  have hs : Icc 0 T ⊆ ⋃ n ∈ Iic (i T), A n := by
    intro t hh
    exact mem_biUnion (hi hh (right_mem_Icc.mpr ht) hh.2 : i t ∈ Iic (i T)) ⟨hh,rfl⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine IntegrableOn.mono_set ?_ hs
  apply (integrableOn_finite_biUnion (finite_Iic _)).mpr
  intro n _
  refine (integrableOn_congr_fun (g:=F n) (fun t ht' => ?_) (ha n)).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp (hf n)).mono_set
      (fun _ h => h.1))
  exact congrArg (fun m => F m t) ht'.2

/-- Take the last time when the proposed bound holds. Above that
point, every smaller index would already give the bound by induction. -/
theorem last_interval {f : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn f (Icc 0 t)) (h₀ : f 0 ≤ C)
    (hd : ∀ a ∈ Icc 0 t, (∀ s ∈ Ioo a t, C < f s) → f t ≤ f a) :
    f t ≤ C := by
  let S := Icc 0 t ∩ f ⁻¹' Iic C
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a,ha,hm⟩ := hs.exists_isMaxOn ⟨0,left_mem_Icc.mpr ht,h₀⟩ continuousOn_id
  refine le_trans (hd a ha.1 ?_) ha.2
  intro s hh
  exact lt_of_not_ge fun he => hh.1.not_ge (isMaxOn_iff.mp hm _ ⟨⟨ha.1.1.trans hh.1.le,hh.2.le⟩,he⟩)

theorem switched_bound (ht : 0 ≤ T) (hi : MonotoneOn i (Icc 0 T)) (h₀ : i 0 = 0)
    (hc : ∀ n, ContinuousOn (F n) (Icc 0 T))
    (hj : ∀ n t, t ∈ Icc 0 T → i t ≤ n → F (n+1) t ≤ F n t)
    (hd : ∀ n a t, 0 ≤ a → a ≤ t → t ≤ T →
      (∀ s ∈ Ioo a t, i s = n) → F n t ≤ F n a) :
    F (i T) T ≤ F 0 0 := by
  suffices ∀ n t, t ∈ Icc 0 T → i t ≤ n → F n t ≤ F 0 0 from
    this _ _ (right_mem_Icc.mpr ht) le_rfl
  intro n
  induction n with
  | zero =>
    intro t h hl
    exact hd _ 0 t le_rfl h.1 h.2 (fun s hs =>
      Nat.eq_zero_of_le_zero ((hi ⟨hs.1.le,hs.2.le.trans h.2⟩ h hs.2.le).trans hl))
  | succ n ih =>
    intro t h hl
    have hz : i 0 ≤ n := h₀.trans_le (Nat.zero_le _)
    have he := left_mem_Icc.mpr ht
    refine last_interval h.1 ((hc _).mono (Icc_subset_Icc_right h.2))
      ((hj n 0 he hz).trans (ih _ he hz)) (fun a ha hh => hd _ _ _ ha.1 ha.2 h.2 ?_)
    intro s hs
    have hv : s ∈ Icc 0 T := ⟨ha.1.trans hs.1.le,hs.2.le.trans h.2⟩
    refine le_antisymm ((hi hv h hs.2.le).trans hl) (Nat.succ_le_of_lt (lt_of_not_ge ?_))
    exact fun hx => (hh s hs).not_ge ((hj n s hv hx).trans (ih s hv hx))

end DeGregorio.Material

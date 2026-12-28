module
public import DeGregorio.InverseMotion
public import DeGregorio.Gluing

/-! # A single characteristic map for every real time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Characteristics


variable {u : Field}

/-- A solution on a symmetric interval, defined smoothly on all of the plane. -/
theorem motion_on (hu : Smooth u) (pu : Periodic u) (R : ℝ) (hr : 0 < R) :
    ∃ X, Smooth X ∧ (∀ a, X 0 a = a) ∧
      ∀ t ∈ Ioo (-R) R, ∀ a, HasDerivAt (fun s => X s a) (u t (X t a)) t := by
  obtain ⟨c,hc,hs,hi⟩ := Galerkin.clamp hr (lt_add_one R)
  have h₀ : c 0 = 0 := (hi 0 ⟨(neg_lt_zero.mpr hr).le,hr.le⟩).eq_of_nhds
  obtain ⟨X,hX⟩ := paths hu pu (lt_trans hr (lt_add_one R)) hc h₀ hs
  refine ⟨X,hX.smooth (smooth_rescaled hu hc),hX.initial,fun t ht a => ?_⟩
  have hh := hi t (Ioo_subset_Icc_self ht)
  have he := hX.equation t a
  rw [rescaled,hh.eq_of_nhds,hh.deriv_eq,deriv_id,one_mul,id_eq] at he
  exact he

theorem global_motion (hu : Smooth u) (pu : Periodic u) : ∃ X, Motion u X := by
  have win (t : ℝ) : t ∈ Ioo (-(|t|+1)) (|t|+1) := by
    constructor <;> linarith only [le_abs_self t,neg_le_abs t]
  choose Y hY h₀ hODE using fun t : ℝ => motion_on hu pu (|t|+1) (by positivity)
  let X : Field := fun t => Y t t
  have hloc (t : ℝ) : X =ᶠ[𝓝 t] Y t := by
    filter_upwards [Ioo_mem_nhds (win t).1 (win t).2] with s hs
    let R := min (|s|+1) (|t|+1)
    have h₁ : Ioo (-R) R ⊆ Ioo (-(|s|+1)) (|s|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have h₂ : Ioo (-R) R ⊆ Ioo (-(|t|+1)) (|t|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have hs' : s ∈ Ioo (-R) R := by
      rw [mem_Ioo,neg_lt,lt_min_iff,lt_min_iff]
      exact ⟨⟨neg_lt.mp (win s).1,neg_lt.mp hs.1⟩,(win s).2,hs.2⟩
    funext a
    exact unique hu pu (show 0 < R by unfold R; positivity)
      (f:=fun r => Y s r a) (g:=fun r => Y t r a)
      (fun r hr => hODE s r (h₁ hr) a) (fun r hr => hODE t r (h₂ hr) a)
      ((h₀ s a).trans (h₀ t a).symm) hs'
  have hx : Smooth X := smooth_local (fun t => ⟨_,hY t,hloc t⟩)
  refine ⟨X,ContDiff.continuous hx,h₀ 0,fun t a => ?_⟩
  exact (hODE t t (win t) a).congr_of_eventuallyEq
    ((hloc t).mono fun _ h => congrFun h a)

end DeGregorio.Characteristics

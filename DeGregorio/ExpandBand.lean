module
public import DeGregorio.JacobianBand

/-! # A first-contact argument in label radius -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.RegularFlow
open Flow

variable {w u X : Field} {T : ℝ} (h : RegularFlow w u X T)

/-- A bound for the whole past, expanded in label space. There is no
need to differentiate a running extremum or the radius of the band. -/
theorem expand_band {F : Field} {T z r : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ T)
    (hc : Continuous (Function.uncurry F)) (h₀ : ∀ t ∈ Icc 0 T, F t z < 0)
    (himp : ∀ b ∈ Icc 0 r, (∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ b → F t y ≤ 0) →
      ∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ b → F t y < 0) :
    ∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ r → F t y < 0 := by
  let K := Icc 0 T ×ˢ Icc (z-r) (z+r)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(0,z),⟨le_rfl,ht⟩,by simp [hr]⟩
  let G := fun (b : ℝ) (p : ℝ × ℝ) => F p.1 (max (z-b) (min (z+b) p.2))
  have hg : Continuous (Function.uncurry G) :=
    hc.comp (f := fun p : ℝ × ℝ × ℝ => (p.2.1, max (z-p.1) (min (z+p.1) p.2.2)))
      (by fun_prop)
  let M := fun b => sSup (G b '' K)
  have hm : Continuous M := hK.continuous_sSup (f := G) hg
  have scan (b : ℝ) (hb : b ∈ Icc 0 r) :
      (∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ b → F t y ≤ M b) ∧
      (∃ t ∈ Icc 0 T, ∃ y, |y-z| ≤ b ∧ F t y = M b) := by
    have hgb : Continuous (G b) := hg.comp (f := fun p => (b,p)) (by fun_prop)
    constructor
    · intro t ht' y hy
      obtain ⟨h₁,h₂⟩ := abs_le.mp hy
      have hp : (t,y) ∈ K := ⟨ht',by dsimp; constructor <;> linarith [hb.2]⟩
      have e : G b (t,y) = F t y := by
        dsimp only [G]
        rw [min_eq_right (by linarith : y ≤ z+b),max_eq_right (by linarith : z-b ≤ y)]
      rw [← e]
      exact le_csSup (hK.image hgb).bddAbove (mem_image_of_mem _ hp)
    obtain ⟨p,hp,he⟩ := hK.exists_isMaxOn hn hgb.continuousOn
    refine ⟨p.1,hp.1,max (z-b) (min (z+b) p.2),?_,show G b p = M b from ?_⟩
    · rw [abs_le]
      have hv := hb.1
      constructor
      · exact le_sub_iff_add_le.mpr (by linarith [le_max_left (z-b) (min (z+b) p.2)])
      rw [sub_le_iff_le_add']
      exact max_le (by linarith) (min_le_left _ _)
    exact le_antisymm (le_csSup (hK.image hgb).bddAbove (mem_image_of_mem _ hp))
      (csSup_le (hn.image _) (by rintro _ ⟨q,hq,rfl⟩; exact he hq))
  have hstart : M 0 < 0 := by
    obtain ⟨t,ht',y,hy,he⟩ := (scan 0 ⟨le_rfl,hr⟩).2
    rw [← he,sub_eq_zero.mp (abs_nonpos_iff.mp hy)]
    exact h₀ t ht'
  have hend : M r < 0 := by
    by_contra! hf
    obtain ⟨b,hb,he⟩ := intermediate_value_Icc hr hm.continuousOn
      (show (0:ℝ) ∈ Icc (M 0) (M r) from ⟨hstart.le,hf⟩)
    obtain ⟨hl,t,ht',y,hy,hv⟩ := scan b hb
    rw [he] at hl hv
    exact (himp b hb hl t ht' y hy).ne hv
  exact fun t ht' y hy => ((scan r ⟨hr,le_rfl⟩).1 t ht' y hy).trans_lt hend

theorem inner_label {y z a : ℝ} (ha : a ∈ uIcc z y) : |a-z| ≤ |y-z| := by
  have he := abs_le.mp (le_refl |y-z|)
  rcases mem_uIcc.mp ha with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [abs_le] <;>
    constructor <;> linarith [abs_nonneg (y-z)]

include h

/-- If trajectories in the twice-enlarged image have small accumulated
strain differences, the Jacobians stay close on the whole label band. -/
theorem band {z r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ y, |y-z| ≤ r →
      (∀ t ∈ Icc 0 T, |X t y-X t z| ≤ 2 * dx X t z * |y-z|) →
      (∫ t in (0:ℝ)..T, |dx u t (X t y)-dx u t (X t z)|) ≤ 1/8) :
    ∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ r → dx X t y < 2 * dx X t z := by
  let F : Field := fun t y => dx X t y - 2 * dx X t z
  have hc : Continuous (Function.uncurry F) :=
    (ContDiff.continuous h.final.smooth.space_smooth).sub
      ((h.final.smooth.space_smooth.time z).continuous.comp continuous_fst |>.const_mul 2)
  have h₀ (t : ℝ) (ht : t ∈ Icc 0 T) : F t z < 0 := by
    unfold F
    linarith [(h.shrink ht).jac_pos z]
  suffices ∀ t ∈ Icc 0 T, ∀ y, |y-z| ≤ r → F t y < 0 from
    fun t ht y hy => sub_neg.mp (this t ht y hy)
  apply expand_band hr h.time hc h₀
  intro b hb htest t ht y hy
  have hd (v : ℝ) (hv : v ∈ Icc 0 T) :
      |X v y-X v z| ≤ 2 * dx X v z * |y-z| := by
    obtain ⟨a,ha,he⟩ := (h.shrink hv).label_dist z y
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (sub_nonpos.mp (htest v hv a ((inner_label ha).trans hy))) (abs_nonneg _)
  have he := (h.shrink ht).jac_close (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    ((h.log_until z y ht).trans (hg y (hy.trans hb.2) hd))
  unfold F
  linarith only [(abs_le.mp he).2,(h.shrink ht).jac_pos z]

end DeGregorio.RegularFlow

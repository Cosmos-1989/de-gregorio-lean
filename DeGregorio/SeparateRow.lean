module
public import DeGregorio.SignClip

/-! # Bounding equal signs across an inactive or active selected center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material

variable {ι : Type*} {X : ι → ℝ} {Z A : Finset ι} {f : ℝ → ℝ} {a b z r W : ℝ}

variable {Y : ℝ}

theorem small_same (hy : 1 ≤ Y) (hw : 1 ≤ W) (hr : 0 < r) (ha : |a| ≤ Y*r)
    (hb : |b| ≤ Y*r) (h : 2*W*Y*weight Y r*r^2 < same a b) :
    0 < a*b ∧ W < |a| ∧ W < |b| := by
  have hp := zero_lt_one.trans_le hy
  have ht := zero_lt_one.trans_le hw
  have hh := weight_nonneg hy hr.le
  have hv := (show 0 ≤ 2*W*Y*weight Y r*r^2 by positivity).trans_lt h
  refine ⟨(lt_max_iff.mp hv).resolve_right (lt_irrefl _),?_⟩
  have he := mul_le_mul_of_nonneg_right (clip_weight hy hw hr.le)
    (show 0 ≤ Y*r by positivity)
  constructor <;> by_contra! hx
  · have hi := (same_le a b).trans (mul_le_mul (le_min ha hx) hb (abs_nonneg _)
      ((abs_nonneg _).trans (le_min ha hx)))
    linarith only [hi,he,h]
  have hi := (same_le a b).trans (mul_le_mul ha (le_min hb hx) (abs_nonneg _) (by positivity))
  linarith only [hi,he,h]

theorem separate_row (hf : Continuous f) (h : Separates f X A z W)
    (hu : ∀ x, |f x| ≤ |x-z| * Y) (hy : 1 ≤ Y) (hw : 1 ≤ W) (hr : r ∈ Ioc (0:ℝ) π) :
    through same f z r ≤ 2*W*Y*weight Y r + ∑ i ∈ A, through same f (X i) r := by
  let D := 2*W*Y*weight Y r
  let G := fun x => same (f x) (f (x+r))
  have hg : Continuous G := same_cont.comp (hf.prodMk (hf.comp
    (continuous_id.add (continuous_const (y:=r)))))
  have hd : 0 ≤ D := by
    have h₁ := zero_lt_one.trans_le hw
    have h₂ := zero_lt_one.trans_le hy
    have h₃ := weight_nonneg hy hr.1.le
    unfold D
    positivity
  have hb := sub_le_self z hr.1.le
  have hm : Continuous (fun x => G x-D*r^2) := hg.sub continuous_const
  have he := window_cover (Z:=A) (X:=X) hm hg (fun _ => le_max_right _ _) hb hr.1
    (fun x hx hv => by
      have hp : ∀ y, |y-z| ≤ r → |f y| ≤ Y*r := fun y ht =>
        (hu y).trans ((mul_le_mul_of_nonneg_right ht (zero_le_one.trans hy)).trans_eq (mul_comm _ _))
      have ha := hp x (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2,hr.1]⟩)
      have hc := hp (x+r) (abs_le.mpr ⟨by linarith [hx.1,hr.1],by linarith [hx.2]⟩)
      obtain ⟨h₁,h₂,h₃⟩ := small_same hy hw hr.1 ha hc (sub_pos.mp hv)
      exact ⟨sub_le_self _ (by positivity),h x (x+r) ⟨hx.2,by linarith [hx.1]⟩
        (by linarith only [hr.2]) h₁ h₂ h₃⟩)
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel] at he
  unfold through
  rw [← Finset.sum_div,← sub_le_iff_le_add']
  have hh := div_le_div_of_nonneg_right he (pow_nonneg hr.1.le 3)
  rw [sub_div,show r*(D*r^2)/r^3=D by have := hr.1; field_simp] at hh
  exact hh

end DeGregorio.Crossing

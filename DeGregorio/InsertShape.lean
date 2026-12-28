module
public import DeGregorio.InsertLinear

/-! # Uniform size and Lipschitz bounds in the initial labels -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


open scoped ContDiff

def Shape (f : ℝ → ℝ) (z K : ℝ) :=
  ∀ l, Gap f z l → 32*l < 4 →
    (∀ x, |x-z| ≤ 32*l → |f x-insertAt f z l x| ≤ K*l) ∧
    (∀ x y, |x-z| ≤ 32*l → |y-z| ≤ 32*l →
      |(f x-insertAt f z l x)-(f y-insertAt f z l y)| ≤ K*|x-y|)

variable {f : ℝ → ℝ} {z l x y r K : ℝ}

theorem bump_lip : ∃ D : ℝ, 1 ≤ D ∧ ∀ x y : ℝ, |x| ≤ 32 → |y| ≤ 32 →
    |bump x-bump y| ≤ D*|x-y| := by
  have hd := contDiff_infty_iff_deriv.mp (show ContDiff ℝ ∞ bump from bump.contDiff)
  obtain ⟨C,hc⟩ := (isCompact_Icc (a:=(-32:ℝ)) (b:=32)).exists_bound_of_continuousOn
    hd.2.continuous.continuousOn
  refine ⟨max 1 C,le_max_left ..,fun x y hx hy => ?_⟩
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun a _ => hd.1 a) hc (show y ∈ Icc (-32:ℝ) 32 from abs_le.mp hy)
      (show x ∈ Icc (-32:ℝ) 32 from abs_le.mp hx)
  rw [norm_eq_abs,norm_eq_abs] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

theorem cut_lip {D : ℝ} (_hd : 1 ≤ D)
    (hD : ∀ x y : ℝ, |x| ≤ 32 → |y| ≤ 32 → |bump x-bump y| ≤ D*|x-y|)
    (hl : 0 < l) (hr : l ≤ r) (hx : |x-z| ≤ 32*l) (hy : |y-z| ≤ 32*l) :
    l*|cut z r x-cut z r y| ≤ D*|x-y| := by
  have hp := hl.trans_le hr
  have hi := hD ((x-z)/r) ((y-z)/r)
    (by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; linarith)
    (by rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]; linarith)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hp,← mul_div_assoc,le_div_iff₀ hp] at hi
  unfold cut
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans hi

theorem lip_term {a b v w D S : ℝ}
    (hs : 0 ≤ S) (hb : |b| ≤ 32*S*l)
    (hu : |a-b| ≤ S*|x-y|) (hv : v ∈ Icc (0:ℝ) 1)
    (hd : l*|v-w| ≤ D*|x-y|) :
    |a*v-b*w| ≤ (S+32*S*D)*|x-y| := by
  rw [show a*v-b*w=(a-b)*v+b*(v-w) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hv.1]
  linarith only [(mul_le_of_le_one_right (abs_nonneg _) hv.2).trans hu,
    mul_le_mul_of_nonneg_right hb (abs_nonneg (v-w)),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 32*S)]

theorem shape (hf : SmoothDatum f) :
    ∃ K, 1 ≤ K ∧ ∀ z, Shape f z K := by
  obtain ⟨D,hD,hd⟩ := bump_lip
  obtain ⟨S,hs⟩ := test_of_smooth hf
  have hn := hs.nonneg
  let K := S+32*S*D+(1+32*D)
  have hk : 1 ≤ K := by unfold K; nlinarith [mul_nonneg hn (by linarith : 0 ≤ D)]
  refine ⟨32*K,by linarith,fun z l g hcap => ?_⟩
  have hl := g.pos
  have hh (x : ℝ) (hx : |x-z| ≤ 32*l) :
      f x-insertAt f z l x = f x*cut z (4*l) x - (x-z)*cut z l x := by
    rw [g.chart (hx.trans_lt hcap),raw,keep]
    ring
  have he (x y : ℝ) (hx : |x-z| ≤ 32*l) (hy : |y-z| ≤ 32*l) :
      |(f x-insertAt f z l x)-(f y-insertAt f z l y)| ≤ K*|x-y| := by
    have hy' := hs.lip y z
    rw [g.zero,sub_zero] at hy'
    have h₁ := lip_term (l:=l) hn (by linarith only [hy',mul_le_mul_of_nonneg_left hy hn] :
      |f y| ≤ 32*S*l) (hs.lip x y) (cut_mem ..)
        (cut_lip hD hd hl (by linarith : l ≤ 4*l) hx hy)
    have h₂ := lip_term (l:=l) zero_le_one (by linarith only [hy] : |y-z| ≤ 32*1*l)
      (by simp : |x-z-(y-z)| ≤ 1*|x-y|) (cut_mem ..) (cut_lip hD hd hl le_rfl hx hy)
    rw [hh x hx,hh y hy,sub_sub_sub_comm]
    exact ((abs_sub ..).trans (add_le_add h₁ h₂)).trans_eq (by unfold K; ring)
  constructor
  · intro x hx
    have hv := he x z hx (by rw [sub_self,abs_zero]; positivity)
    rw [g.zero,g.center (x:=z) (by simpa using hl.le),sub_self,sub_self,sub_zero] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ K)).trans_eq (by ring))
  exact fun x y hx hy => (he x y hx hy).trans
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end DeGregorio.Material

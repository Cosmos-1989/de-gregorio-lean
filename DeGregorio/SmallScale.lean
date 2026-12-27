module
public import DeGregorio.HeightBarrier
public import DeGregorio.FlatData

/-! # Choosing a uniform radius at every flat label of a fixed profile -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio.Flat

structure SmallScale (K C M A l : ℝ) : Prop where
  gradient : A * l < 1
  initial : M * l ^ 300 < 1
  force : 3 / 2 * squareScale M l ≤ 1 / 100
  transported : M * stretchCost C * l ^ 250 ≤ 1 / 500
  height_gap : height (2 * K) + totalError C M l < height (3 * K / 2)

theorem small_scale {K : ℝ} (hk : 1 ≤ K) (C M A : ℝ) :
    ∃ L ∈ Ioc (0 : ℝ) 1, ∀ l ∈ Icc 0 L, SmallScale K C M A l := by
  have h₁ : ∀ᶠ l in 𝓝 (0 : ℝ), A * l < 1 :=
    (show Continuous (fun l : ℝ => A * l) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ l in 𝓝 (0 : ℝ), M * l ^ 300 < 1 :=
    (show Continuous (fun l : ℝ => M * l ^ 300) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by norm_num))
  have h₃ : ∀ᶠ l in 𝓝 (0 : ℝ), 3 / 2 * squareScale M l < 1 / 100 :=
    (show Continuous (fun l : ℝ => 3 / 2 * squareScale M l) by unfold squareScale; fun_prop
      ).continuousAt.eventually (gt_mem_nhds (by norm_num [squareScale]))
  have h₄ : ∀ᶠ l in 𝓝 (0 : ℝ), M * stretchCost C * l ^ 250 < 1 / 500 :=
    (show Continuous (fun l : ℝ => M * stretchCost C * l ^ 250) by fun_prop
      ).continuousAt.eventually (gt_mem_nhds (by norm_num))
  have he := height_strict (x := 3 * K / 2) (y := 2 * K) (by linarith) (by linarith)
  have h₅ : ∀ᶠ l in 𝓝 (0 : ℝ), height (2*K) + totalError C M l < height (3*K/2) :=
    (show Continuous (fun l : ℝ => height (2*K) + totalError C M l) by
      unfold totalError loss squareScale
      fun_prop).continuousAt.eventually (gt_mem_nhds (by
        simpa [totalError, loss, squareScale] using he))
  have hn : {l | SmallScale K C M A l} ∈ 𝓝 (0 : ℝ) := by
    filter_upwards [h₁,h₂,h₃,h₄,h₅] with l hl hm hf ht hh
    exact ⟨hl,hm,hf.le,ht.le,hh⟩
  obtain ⟨v,u,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  refine ⟨min (u / 2) 1, ⟨lt_min (half_pos hu.2) zero_lt_one, min_le_right _ _⟩, ?_⟩
  intro l hl
  exact hs ⟨hu.1.trans_le hl.1, hl.2.trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hu.2))⟩

def firstBound (q : ℝ → ℝ) := max 0 (supNorm (deriv q))
def secondBound (q : ℝ → ℝ) := 6 * supNorm (deriv (deriv q)) ^ 2

theorem second_bound {q : ℝ → ℝ} (hq : SmoothDatum q) (x : ℝ) :
    6 * deriv (deriv q) x ^ 2 ≤ secondBound q := by
  have he := jet_bound hq.derivative.derivative x
  have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hs
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

theorem initial_bound {q : ℝ → ℝ} (hq : SmoothDatum q) {a b K : ℝ}
    (hk : 1 ≤ K) (he : 2 * K ≤ q a) (hs : firstBound q * (b-a) < 1)
    {x : ℝ} (hx : x ∈ Icc a b) : K < q x := by
  have hd := distance_bound hq (show 0 ≤ firstBound q from le_max_left _ _)
    (fun y _ => (jet_bound hq.derivative y).trans (le_max_right _ _))
    (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  linarith only [hk, he, hs, (abs_le.mp hd).1]

end DeGregorio.Flat

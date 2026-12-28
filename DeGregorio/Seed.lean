module
public import DeGregorio.CapRange

/-! # Data at one isolated expanding label -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material
open Flux


structure Seed {f : ℝ → ℝ} {U : ℝ} (p : Plan f U) (z : ℝ) where
  a : ℝ
  C : ℝ
  K : ℝ
  pos : 0 < a
  narrow : a ≤ 1
  small : 4096*p.B*a ≤ 1
  simple : deriv f z ≠ 0 → 2*p.B*a ≤ |deriv f z|
  zero : f z = 0
  isolated : ∀ x, |x-z| ≤ 32*a → f x = 0 → x = z
  large : 65536 ≤ C
  first : 2*U^2 ≤ a*C
  one : 1 ≤ K
  shape : Shape f z K

variable {f : ℝ → ℝ} {U z R : ℝ} {p : Plan f U}

theorem seed (p : Plan f U) (hf : SmoothDatum f) (hz : IsolatedZero f z) :
    Nonempty (Seed p z) := by
  obtain ⟨d,hd,hi⟩ := isolation_radius hz
  obtain ⟨K,hK,hs⟩ := shape hf
  have hb := p.profile.pos
  obtain ⟨s,h₁,h₂⟩ : ∃ s > 0, deriv f z ≠ 0 → s ≤ |deriv f z| := by
    by_cases h : deriv f z = 0
    · exact ⟨1,one_pos,fun g => (g h).elim⟩
    exact ⟨_,abs_pos.mpr h,fun _ => le_rfl⟩
  let a := min (min 1 d) (min (1/(4096*p.B)) (s/(2*p.B)))
  have ha : 0 < a := by unfold a; positivity
  let C := max 65536 (2*U^2/a)
  refine ⟨a,C,K,ha,le_trans (min_le_left _ _) (min_le_left _ _),?_,?_,hz.1,
    fun x hx => hi x (hx.trans ?_),le_max_left _ _,?_,hK,hs z⟩
  · rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  · intro h
    apply le_trans _ (h₂ h)
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact mul_le_mul_of_nonneg_left
      (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num)
  rw [mul_comm a,← div_le_iff₀ ha]
  exact le_max_right _ _

namespace Seed
variable (d : Seed p z)

def threshold := max (max p.limit (1/d.a)) (8192*d.C)
def gamma := if deriv f z = 0 then (1:ℝ)/4 else |deriv f z|/8
def outer := max p.H (testConstant d.C)
def bill := max p.limit (p.expense d.K)

theorem slope_pos : 0 < gamma (f:=f) (z:=z) := by
  unfold gamma
  split
  · norm_num
  next hh => exact div_pos (abs_pos.mpr hh) (by norm_num)

include d
theorem bill_one : 1 ≤ d.bill :=
  le_trans (by linarith only [p.large] : 1 ≤ p.limit) (le_max_left _ _)

theorem outer_one : 1 ≤ d.outer :=
  le_trans (by linarith only [p.slope_one,p.slope_price] : 1 ≤ p.H) (le_max_left _ _)

theorem scale (hr : d.threshold ≤ R) : Scale d.C R d.a :=
  ⟨p.large.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hr)),d.large,d.pos⟩

theorem range (hr : d.threshold ≤ R) :
    p.limit ≤ R ∧ 1/d.a ≤ R ∧ 8192*d.C ≤ R := by
  simpa only [threshold,max_le_iff,and_assoc] using hr

end Seed
end DeGregorio.Material

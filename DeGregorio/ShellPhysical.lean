module
public import DeGregorio.ShellPressure

/-! # An estimate from physical tube data at a fixed center -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

def interaction (w : ℝ → ℝ) (z : ℝ) := both (arm w z 1) (arm w z (-1))

def testedMass (w : ℝ → ℝ) (z : ℝ) := tested (arm w z 1) (arm w z (-1))

structure Data (w : ℝ → ℝ) (z K R d : ℝ) : Prop where
  smooth : SmoothDatum w
  k : 1 ≤ K
  r : 0 < R
  bound : ∀ x, |w x| ≤ |x-z| * R
  local_bound : ∀ x, |x-z| ≤ d → |w x| ≤ |x-z| * K
  cover : ∀ ε : ℝ, |ε| = 1 → ∃ (n : ℕ) (U : ℝ) (a b : Fin n → ℝ),
    Pieces.Cover (fun r => ε*w (z+ε*r)) 1 U a b ∧
      U + 2*(n:ℝ)*factor (coeff w 0).re R ≤ K

def Test (w : ℝ → ℝ) (z K R d D N : ℝ) :=
  ∀ t ∈ Ioc (0:ℝ) 1, d < t → testedMass w z t ≤ K*(√D*N*t^2*√t + t^2/R)

namespace Data
variable {u w : ℝ → ℝ} {z K R d D N : ℝ} (h : Data w z K R d)
include h

theorem center (hu : SmoothDatum u) (hh : Hilbert w (deriv u))
    (hd : 0 ≤ D) (hn : 0 < N) (ht : Test w z K R d D N) :
    Center (arm w z 1) (arm w z (-1)) K R (1+Pressure.P u z) D N (2*Fisher.mass w) := by
  have cw := h.smooth.1.continuous
  have hr : |(1:ℝ)| = 1 := abs_one
  have hl : |(-1:ℝ)| = 1 := by norm_num
  have hp (ε : ℝ) (he : |ε| = 1) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
      size (arm w z ε) s ≤ K * √(1+Pressure.P u z) * s := by
    obtain ⟨n,U,a,b,hc,hk⟩ := h.cover ε he
    exact arm_pressure h.smooth hu hh h.r h.bound he hc (by simpa using hk) hs
  refine ⟨arm_cont cw _ _,arm_cont cw _ _,h.k,h.r,add_nonneg zero_le_one (pressure_nn hu z),
    hd,hn,?_,fun s hs => ⟨hp _ hr s hs,hp _ hl s hs⟩,?_,fun _ hs =>
      ⟨arm_large h.smooth Moment.right z hs,arm_large h.smooth Moment.left z hs⟩⟩
  · exact fun _ hs => ⟨arm_linear cw hr hs.1.le h.r.le (fun x _ => h.bound x),
      arm_linear cw hl hs.1.le h.r.le (fun x _ => h.bound x)⟩
  intro t hs
  rcases le_or_gt t d with he|he
  · have hi (x) (hx : |x-z| ≤ t) := h.local_bound x (hx.trans he)
    have hk := zero_le_one.trans h.k
    exact .inl ⟨arm_linear cw hr hs.1.le hk hi,arm_linear cw hl hs.1.le hk hi⟩
  exact .inr (ht t hs he)

theorem physical (hu : SmoothDatum u) (hh : Hilbert w (deriv u))
    (hd : 0 ≤ D) (hn : 0 < N) (ht : Test w z K R d D N) {b : ℝ} (hb : 0 < b) :
    Integrable (interaction w z) quadrant ∧ (∫ p, interaction w z p ∂quadrant) ≤
      12*K^2*((1+(2*Fisher.mass w)^2) + (1+Pressure.P u z)*N/b + b^2*D) :=
  (h.center hu hh hd hn ht).estimate hb

end Data
end DeGregorio.Shell

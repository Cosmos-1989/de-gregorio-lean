module
public import DeGregorio.ShellCenter

/-! # Two one-sided mass tests control the positive part of the product -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Shell
open Ray

structure Center (f g : ℝ → ℝ) (K R P D N M : ℝ) : Prop where
  cf : Continuous f
  cg : Continuous g
  k : 1 ≤ K
  r : 0 < R
  p : 0 ≤ P
  d : 0 ≤ D
  n : 0 < N
  small : ∀ t ∈ Ioc (0:ℝ) 1, size f t ≤ R*t^2 ∧ size g t ≤ R*t^2
  pressure : ∀ t ∈ Ioc (0:ℝ) 1, size f t ≤ K*√P*t ∧ size g t ≤ K*√P*t
  tube : ∀ t ∈ Ioc (0:ℝ) 1, (size f t ≤ K*t^2 ∧ size g t ≤ K*t^2) ∨
    tested f g t ≤ K*(√D*N*t^2*√t + t^2/R)
  large : ∀ t : ℝ, 1 < t → size f t ≤ M*t ∧ size g t ≤ M*t

namespace Center
variable {f g : ℝ → ℝ} {K R P D N M : ℝ} (h : Center f g K R P D N M)
include h

theorem lift_small {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    size f t ≤ K*R*t^2 ∧ size g t ≤ K*R*t^2 := by
  have he := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h.r.le h.k) (sq_nonneg t)
  exact ⟨(h.small _ ht).1.trans he,(h.small _ ht).2.trans he⟩

theorem plus : Tube (pos f) (pos g) K R P D N M := by
  refine ⟨pos_cont h.cf,pos_cont h.cg,fun _ _ => le_max_right _ _,fun _ _ => le_max_right _ _,
    h.k,h.r,h.p,h.d,h.n,fun _ ht => (pos_mass h.cf ht.1.le).trans (h.lift_small ht).1,
    fun _ ht => ⟨(pos_mass h.cf ht.1.le).trans (h.pressure _ ht).1,
      (pos_mass h.cg ht.1.le).trans (h.pressure _ ht).2⟩,?_,?_⟩
  · intro t ht
    rcases h.tube t ht with hh|hh
    · exact .inl ⟨(pos_mass h.cf ht.1.le).trans hh.1,(pos_mass h.cg ht.1.le).trans hh.2⟩
    exact .inr ((le_add_of_nonneg_left (mass_nonneg (f:=neg f)
      (fun _ _ => le_max_right _ _) ht.1.le)).trans hh)
  · intro t ht
    have hu := zero_le_one.trans ht.le
    exact ⟨(pos_mass h.cf hu).trans (h.large _ ht).1,(pos_mass h.cg hu).trans (h.large _ ht).2⟩

theorem minus : Tube (neg g) (neg f) K R P D N M := by
  refine ⟨neg_cont h.cg,neg_cont h.cf,fun _ _ => le_max_right _ _,fun _ _ => le_max_right _ _,
    h.k,h.r,h.p,h.d,h.n,fun _ ht => (neg_mass h.cg ht.1.le).trans (h.lift_small ht).2,
    fun _ ht => ⟨(neg_mass h.cg ht.1.le).trans (h.pressure _ ht).2,
      (neg_mass h.cf ht.1.le).trans (h.pressure _ ht).1⟩,?_,?_⟩
  · intro t ht
    rcases h.tube t ht with hh|hh
    · exact .inl ⟨(neg_mass h.cg ht.1.le).trans hh.2,(neg_mass h.cf ht.1.le).trans hh.1⟩
    exact .inr ((le_add_of_nonneg_right (mass_nonneg (f:=pos g)
      (fun _ _ => le_max_right _ _) ht.1.le)).trans hh)
  · intro t ht
    have hu := zero_le_one.trans ht.le
    exact ⟨(neg_mass h.cg hu).trans (h.large _ ht).2,(neg_mass h.cf hu).trans (h.large _ ht).1⟩

theorem estimate {b : ℝ} (hb : 0 < b) :
    Integrable (both f g) quadrant ∧ (∫ p, both f g p ∂quadrant) ≤
      12*K^2*((1+M^2) + P*N/b + b^2*D) :=
  signed_estimate h.plus h.minus hb

end Center
end DeGregorio.Shell

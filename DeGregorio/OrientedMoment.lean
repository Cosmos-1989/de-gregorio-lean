module
public import DeGregorio.MomentTransport

/-! # The two signed orientations based at a point -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment

def oriented (ε : ℝ) (f : ℝ → ℝ) (z r : ℝ) := ε * f (z + ε*r)

def relative (ε : ℝ) (u : ℝ → ℝ) (z r : ℝ) := ε * (u (z + ε*r) - u z)

def direction (ε : ℝ) := ε = 1 ∨ ε = -1

theorem right : direction 1 := Or.inl rfl
theorem left : direction (-1) := Or.inr rfl

variable {ε : ℝ} {f : ℝ → ℝ} (h : direction ε)
include h

theorem turn_periodic (hp : Function.Periodic f (2*π)) (z r : ℝ) :
    f (z + ε*(r+2*π)) = f (z + ε*r) := by
  rcases h with rfl | rfl
  · rw [one_mul,one_mul,← add_assoc,hp]
  rw [show z + -1*(r+2*π) = z + -1*r - 2*π by ring,hp.sub_eq]

theorem oriented_data (hf : SmoothDatum f) (z : ℝ) :
    SmoothDatum (oriented ε f z) :=
  ⟨contDiff_const.mul (hf.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))),
    fun r => congrArg (ε * ·) (turn_periodic h hf.2 z r)⟩

theorem relative_data (hf : SmoothDatum f) (z : ℝ) :
    SmoothDatum (relative ε f z) := by
  refine ⟨contDiff_const.mul ((hf.1.comp (contDiff_const.add
    (contDiff_const.mul contDiff_id))).sub contDiff_const),?_⟩
  intro r
  rw [relative,relative,turn_periodic h hf.2]

theorem oriented_deriv (hf : SmoothDatum f) (z r : ℝ) :
    deriv (oriented ε f z) r = deriv f (z+ε*r) := by
  have ht := ((hasDerivAt_id' r).const_mul ε).const_add z
  have he := ((slope hf (z+ε*r)).comp r ht).const_mul ε
  exact (he.congr_deriv (by rcases h with rfl | rfl <;> ring :
    ε * (deriv f (z+ε*r) * (ε * 1)) = deriv f (z+ε*r))).deriv

theorem relative_deriv (hf : SmoothDatum f) (z r : ℝ) :
    deriv (relative ε f z) r = deriv f (z+ε*r) := by
  have ht := ((hasDerivAt_id' r).const_mul ε).const_add z
  have he := (((slope hf (z+ε*r)).comp r ht).sub_const (f z)).const_mul ε
  exact (he.congr_deriv (by rcases h with rfl | rfl <;> ring :
    ε * (deriv f (z+ε*r) * (ε * 1)) = deriv f (z+ε*r))).deriv

omit h in
theorem oriented_zero {z : ℝ} (hz : f z = 0) : oriented ε f z 0 = 0 := by
  rw [oriented,mul_zero,add_zero,hz,mul_zero]

omit h in
theorem relative_zero (f : ℝ → ℝ) (z : ℝ) : relative ε f z 0 = 0 := by
  rw [relative,mul_zero,add_zero,sub_self,mul_zero]

theorem work_oriented {u : ℝ → ℝ} (hu : SmoothDatum u) (f : ℝ → ℝ) (z r : ℝ) :
    work (oriented ε f z) (relative ε u z) r =
      ε * f (z+ε*r)/r^2 * (deriv u (z+ε*r) - (u (z+ε*r)-u z)/(ε*r)) := by
  rw [work,relative_deriv h hu,oriented,relative]
  rcases h with rfl | rfl
  · rw [one_mul (u _ - _),one_mul r]
  simp only [neg_one_mul,div_neg,neg_div]

end DeGregorio.Moment

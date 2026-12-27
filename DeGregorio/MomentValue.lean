module
public import DeGregorio.MomentLine

/-!
# The finite part on the full line

The two rays have the same derivative at the origin. Their constants
cancel even when the base point is not a zero. Only the derivative
produces a subtraction, with its sign.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment

def value (f : ℝ → ℝ) (z : ℝ) :=
  finite (oriented 1 f z) + finite (oriented (-1) f z)

def truncated (f : ℝ → ℝ) (z a : ℝ) :=
  (∫ x in {x | a < |x|}, signed f z x) - 2*deriv f z*log (1/a)

variable {f g : ℝ → ℝ} {a : ℝ}

theorem finite_add (hf : SmoothDatum f) (hg : SmoothDatum g) :
    finite (f+g) = finite f + finite g := by
  have he := ((slope hf 0).add (slope hg 0)).deriv
  have ht : residual (f+g) = fun x => residual f x + residual g x := by
    funext x
    simp only [residual,Pi.add_apply,he]
    ring
  rw [finite,ht,integral_add (residual_int hf).integrable (residual_int hg).integrable]
  rfl

theorem signed_integral (hf : SmoothDatum f) (z : ℝ) (ha : 0 < a) :
    IntegrableOn (signed f z) {x | a < |x|} ∧
    (∫ r in Ioi a, (oriented 1 f z + oriented (-1) f z) r / r^2) =
      ∫ x in {x | a < |x|}, signed f z x := by
  obtain ⟨hp,hn,he,hg⟩ := turns (g := signed f z)
    (G := fun ε r => oriented ε f z r / r^2) ha.le
    (fun _ h => quotient_int (oriented_data h hf z) ha) (fun _ h _ hr => signed_eq h hr)
  simp only [Pi.add_apply,add_div]
  rw [integral_add (quotient_int (oriented_data right hf z) ha).integrable
    (quotient_int (oriented_data left hf z) ha).integrable,he,hg]
  exact split_line ha.le hp hn

theorem value_limit (hf : SmoothDatum f) (z : ℝ) :
    Tendsto (truncated f z) (𝓝[>] 0) (𝓝 (value f z)) := by
  have hp := oriented_data right hf z
  have hn := oriented_data left hf z
  have hs : SmoothDatum (oriented 1 f z + oriented (-1) f z) :=
    ⟨hp.1.add hn.1,fun r => by rw [Pi.add_apply,Pi.add_apply,hp.2,hn.2]⟩
  have hz : (oriented 1 f z + oriented (-1) f z) 0 = 0 := by
    simp [oriented]
  have hv := finite_limit hs hz
  rw [finite_add hp hn,((slope hp 0).add (slope hn 0)).deriv,
    oriented_deriv right hf,oriented_deriv left hf,mul_zero,mul_zero,add_zero,← two_mul] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with a ha
  rw [truncated,(signed_integral hf z ha).2]

theorem limit_eq (hf : SmoothDatum f) (z : ℝ) :
    limUnder (𝓝[>] 0) (truncated f z) = value f z :=
  (value_limit hf z).limUnder_eq

end DeGregorio.Moment

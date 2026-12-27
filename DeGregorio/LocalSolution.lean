module
public import DeGregorio.Uniqueness

/-!
# Regular solutions on intervals and time reversal

A patch consists of smooth periodic extensions together with a solution
on an open interval containing the initial time. The equations are
required only there. Only smoothness and periodicity are used outside it.
-/

@[expose] public section
noncomputable section
open Set Real Filter Topology
open scoped ContDiff
namespace DeGregorio

def reverseTime (f : Field) : Field := fun t x => -f (-t) x

theorem Smooth.reverse {f : Field} (hf : Smooth f) : Smooth (reverseTime f) :=
  (ContDiff.comp (f := fun z : ℝ × ℝ => (-z.1,z.2)) hf
    (contDiff_fst.neg.prodMk contDiff_snd)).neg

theorem Periodic.reverse {f : Field} (hf : Periodic f) : Periodic (reverseTime f) :=
  fun t x => congrArg Neg.neg (hf (-t) x)

theorem Smooth.reverse_x {f : Field} (hf : Smooth f) (t x : ℝ) :
    dx (reverseTime f) t x = -dx f (-t) x := (hf.space_deriv (-t) x).fun_neg.deriv

theorem Smooth.reverse_t {f : Field} (hf : Smooth f) (t x : ℝ) :
    dt (reverseTime f) t x = dt f (-t) x := by
  have he := ((hf.time_deriv (-t) x).comp t (hasDerivAt_id' t).fun_neg).fun_neg.deriv
  simpa only [mul_neg, mul_one, neg_neg] using! he

theorem Hilbert.neg {f g : ℝ → ℝ} (h : Hilbert f g) :
    Hilbert (fun x => -f x) (fun x => -g x) := by
  intro n
  have hn (w : ℝ → ℝ) : coeff (fun x => -w x) n = -coeff w n := by
    simp only [Fourier.integral_formula, Complex.ofReal_neg, mul_neg,
      intervalIntegral.integral_neg, smul_neg]
  rw [hn, hn, h n, mul_neg]

theorem EvolvesAt.reverse {w u : Field} {t : ℝ} (h : EvolvesAt w u (-t)) :
    EvolvesAt (reverseTime w) (reverseTime u) t := by
  refine ⟨h.hw.reverse, h.hu.reverse, h.pw.reverse, h.pu.reverse, ?_, ?_⟩
  · have he : Tendsto (fun s : ℝ => -s) (𝓝 t) (𝓝 (-t)) := continuous_neg.continuousAt
    filter_upwards [he.eventually h.strain] with s hs
    rw [show dx (reverseTime u) s = fun x => -dx u (-s) x from funext (h.hu.reverse_x s)]
    exact hs.neg
  · intro x
    rw [material, h.hw.reverse_t, h.hw.reverse_x, h.hu.reverse_x, reverseTime, reverseTime,
      neg_mul_neg, neg_mul_neg]
    exact h.equation x

/-- Regular extensions give genuine two-sided derivatives on the interval. -/
structure Patch (w₀ : ℝ → ℝ) where
  w : Field
  u : Field
  left : ℝ
  right : ℝ
  around : (0 : ℝ) ∈ Ioo left right
  initial : w 0 = w₀
  valid : ∀ t ∈ Ioo left right, EvolvesAt w u t
  normalized : ∀ t ∈ Ioo left right, (∫ x in (0 : ℝ)..(2 * π), u t x) = 0

namespace Patch
variable {w₀ : ℝ → ℝ}

def covers (p : Patch w₀) (t : ℝ) : Prop := t ∈ Ioo p.left p.right

theorem agree (p q : Patch w₀) {t : ℝ} (hp : p.covers t) (hq : q.covers t) :
    p.w t = q.w t ∧ p.u t = q.u t := by
  have hs : uIcc 0 t ⊆ Ioo p.left p.right := ordConnected_Ioo.uIcc_subset p.around hp
  have hs' : uIcc 0 t ⊆ Ioo q.left q.right := ordConnected_Ioo.uIcc_subset q.around hq
  exact Energy.unique_at t (fun s h => p.valid s (hs h)) (fun s h => q.valid s (hs' h))
    (fun s h => p.normalized s (hs h)) (fun s h => q.normalized s (hs' h))
    (p.initial.trans q.initial.symm)

def backwards (p : Patch (fun x => -w₀ x)) : Patch w₀ where
  w := reverseTime p.w
  u := reverseTime p.u
  left := -p.right
  right := -p.left
  around := ⟨neg_neg_of_pos p.around.2, neg_pos.mpr p.around.1⟩
  initial := by funext x; simp [reverseTime,p.initial]
  valid := fun t ht => (p.valid (-t)
    ⟨by linarith [ht.2],by linarith [ht.1]⟩).reverse
  normalized := fun t ht => by
    simp only [reverseTime, intervalIntegral.integral_neg]
    rw [p.normalized (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩, neg_zero]

theorem backwards_covers (p : Patch (fun x => -w₀ x)) {t : ℝ} (h : p.covers (-t)) :
    p.backwards.covers t := by
  change -p.right < t ∧ t < -p.left
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

end Patch
end DeGregorio

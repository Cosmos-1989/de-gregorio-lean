module
public import DeGregorio.FourierSeries

/-!
# Products and Hilbert transforms of absolutely convergent Fourier series

Keep both input indices until the algebraic cancellation. The change of
variables (k,i) ↦ (i,k−i) groups the terms by their output frequency,
including the group with frequency zero.
-/

@[expose] public section
noncomputable section
open Real
namespace DeGregorio.Fourier

abbrev Pairs := ℤ × ℤ → ℂ

def total (z : ℤ × ℤ) := z.1 + z.2
def wave (a : Pairs) (x : ℝ) (z : ℤ × ℤ) := a z * basis (total z) x
def group (a : Pairs) (k : ℤ) := ∑' i, a (i,k-i)
def transformed (a : Pairs) (z : ℤ × ℤ) := hilbertSymbol (total z) * a z
def times (f g : ℝ → ℝ) (z : ℤ × ℤ) := coeff f z.1 * coeff g z.2

def shuffle : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun z := (z.2,z.1-z.2)
  invFun z := (z.1+z.2,z.1)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp

structure Expands (f : ℝ → ℝ) (a : Pairs) : Prop where
  summable : Summable a
  sum : ∀ x : ℝ, HasSum (wave a x) (f x : ℂ)

theorem wave_summable {a : Pairs} (hs : Summable a) (x : ℝ) : Summable (wave a x) :=
  .of_norm_bounded hs.norm (fun z => by simp [wave, basis_norm])

theorem hsymbol_norm (n : ℤ) : ‖hilbertSymbol n‖ ≤ 1 := by
  unfold hilbertSymbol
  split_ifs <;> simp

theorem transformed_summable {a : Pairs} (hs : Summable a) : Summable (transformed a) := by
  refine .of_norm_bounded hs.norm (fun z => ?_)
  rw [transformed, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hsymbol_norm _)

theorem regroup {a : Pairs} (hs : Summable a) {y : ℂ} (x : ℝ) :
    HasSum (wave a x) y ↔ HasSum (fun k => group a k * basis k x) y := by
  have hw := (wave_summable hs x).comp_injective shuffle.injective
  have he : (fun k => ∑' i, (wave a x ∘ shuffle) (k,i)) =
      fun k => group a k * basis k x := by
    funext k
    simp only [Function.comp_apply, wave, shuffle, Equiv.coe_fn_mk, total, show ∀ i k : ℤ, i + (k-i) = k from fun i k => by ring, group]
    rw [← tsum_mul_right]
  have h' := hw.prod
  rw [he] at h'
  rw [(wave_summable hs x).hasSum_iff, h'.hasSum_iff, ← shuffle.tsum_eq (wave a x)]
  change (∑' z, (wave a x ∘ shuffle) z) = y ↔ _
  rw [hw.tsum_prod, he]

theorem Expands.coefficients {f : ℝ → ℝ} {a : Pairs} (he : Expands f a) (hf : SmoothDatum f) :
    coeff f = group a :=
  identify hf (fun x => (regroup he.summable x).mp (he.sum x))

theorem Expands.hilbert {f g : ℝ → ℝ} {a : Pairs} (he : Expands f a) (hf : SmoothDatum f)
    (hg : SmoothDatum g) (hh : Hilbert f g) : Expands g (transformed a) := by
  have hs := transformed_summable he.summable
  have heq : group (transformed a) = coeff g := by
    funext k
    rw [hh k, he.coefficients hf]
    simp only [group, transformed, total, show ∀ i k : ℤ, i + (k-i) = k from fun i k => by ring, tsum_mul_left]
  refine ⟨hs, fun x => (regroup hs x).mpr ?_⟩
  rw [heq]
  exact inversion hg x

theorem Expands.sub {f g : ℝ → ℝ} {a b : Pairs} (ha : Expands f a) (hb : Expands g b) :
    Expands (fun x => f x - g x) (fun z => a z - b z) := by
  refine ⟨ha.summable.sub hb.summable, fun x => ?_⟩
  rw [Complex.ofReal_sub]
  exact ((ha.sum x).sub (hb.sum x)).congr_fun (fun z => by simp only [wave, sub_mul])

theorem product {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g) :
    Expands (fun x => f x * g x) (times f g) := by
  have hp := summable_mul_of_summable_norm (summable hf).norm (summable hg).norm
  refine ⟨hp, fun x => (wave_summable hp x).hasSum_iff.mpr ?_⟩
  rw [Complex.ofReal_mul, ← (inversion hf x).tsum_eq, ← (inversion hg x).tsum_eq,
    tsum_mul_tsum_of_summable_norm (inversion hf x).summable.norm (inversion hg x).summable.norm]
  refine tsum_congr (fun z => ?_)
  simp only [wave, total, basis_add]
  ring

theorem symmetrize {a : Pairs} {v : ℂ} (ha : HasSum a v) :
    HasSum (fun z : ℤ × ℤ => a z + a z.swap) (v + v) :=
  ha.add ((Equiv.prodComm ℤ ℤ).hasSum_iff.mpr ha)

end DeGregorio.Fourier

module
public import DeGregorio.ExteriorPole
public import DeGregorio.MeanGap
public import DeGregorio.IteratedPV

/-! # Only the assigned interval contains the principal value pole -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Ray Moment Line Mixed


def externalPair (v b : ℝ → ℝ) (r s : ℝ) :=
  v r * (flipped b s * K r s) - v r * ((b s - v s) * rawOne r s)

variable {r P l y : ℝ} {v b : ℝ → ℝ}

theorem insert_exterior (hi : IsPV (fun s => v s * rawOne r s) r y)
    (ht : IntegrableOn (fun s => (b s-v s)*rawOne r s) (Ioi 0)) :
    IsPV (fun s => b s * rawOne r s) r
      (y + ∫ s in Ioi (0:ℝ), (b s-v s)*rawOne r s) := by
  have he := hi.sub ((IsPV.regular ht r).scale (-1))
  rw [neg_one_mul,sub_neg_eq_add] at he
  exact he.congr (fun s _ _ => by ring)

theorem internal_pole (hb : Flux.Test b P) (h₀ : b 0 = 0) (hv : Continuous v)
    (he : ∀ t ∈ Ioo (0:ℝ) l, v t = b t) (hz : ∀ t, l ≤ t → v t = 0)
    (hr : 0 < r) (hi : IsPV (fun s => v s * rawOne r s) r y) :
    IntegrableOn (externalPair v b r) (Ioi 0) ∧
      (∫ s in Ioi (0:ℝ), externalPair v b r s) =
        action v (transform b) r + v r*y := by
  rcases lt_or_ge r l with hl|hl
  · have ht := exterior_int hb hv he hz hr hl
    have hx := cross_int (flip_test hb) (flip_zero h₀) hr
    have hu := split_strain hb h₀ hr (insert_exterior hi ht)
    have ha := hx.integrable.const_mul (v r)
    have hd := ht.integrable.const_mul (v r)
    refine ⟨ha.sub hd,?_⟩
    unfold externalPair action
    rw [integral_sub ha hd, integral_const_mul, integral_const_mul,hu,cross]
    ring
  have ho : externalPair v b r = fun _ => 0 := by
    funext s
    simp [externalPair,hz r hl]
  rw [ho]
  exact ⟨integrableOn_zero,by simp [hz r hl,action]⟩

end DeGregorio.Local

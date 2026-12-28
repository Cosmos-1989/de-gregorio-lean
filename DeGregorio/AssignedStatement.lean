module
public import DeGregorio.UniqueBound

/-! # Endpoint renormalization and the single-period bound -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Fisher Gaps


open scoped Classical ContDiff

theorem masked_endpoint (f v : ℝ → ℝ) (B b : ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hb : 0 < B)
    (hl : ∀ x y, |deriv f x - deriv f y| ≤ B*|x-y|)
    (h₀ : f 0 = 0) (h₁ : f b = 0) (hs : b ∈ Ioc 0 (2*π))
    (hv : Continuous v) (hn : ∀ r, 0 ≤ v r) (hf' : ∀ r, v r ≤ |f r|)
    (ho : ∀ r, b ≤ r → v r = 0)
    (hi : (∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = 0) ∨
      ∀ r ∈ Ioo (0:ℝ) (|deriv f 0|/B), v r = |f r|) :
    ∃ s M : ℝ, 0 ≤ s ∧ s ≤ |deriv f 0| ∧
      Tendsto (fun r => v r/r) (𝓝[>] (0:ℝ)) (𝓝 s) ∧
      Tendsto (fun a => (∫ r in a..2*π, v r/r^2) - s*log (1/a))
        (𝓝[>] (0:ℝ)) (𝓝 M) ∧
      M ≤ (∫ r in (0:ℝ)..b, min ((deriv f r)^2/|f r|) (4*B)) + 14*|deriv f 0| := by
  have h : Masked f v B b :=
    ⟨⟨hf,hp⟩,⟨hf.differentiable (by simp),hp,hb,hl⟩,h₀,h₁,hs,hv,hn,hf',ho,hi⟩
  obtain ⟨ht,ha,hb'⟩ := h.asymptotics
  exact ⟨_,_,ha,hb',ht.limit,ht.cutoff_limit,h.bound⟩

theorem disjoint_hardy (f : ℝ → ℝ) (E : Set ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : Function.Periodic f (2*π)) (hs : ∀ l r, (E ∩ Icc l r).Finite)
    (he : ∀ x, x+2*π ∈ E ↔ x ∈ E)
    (a : ℝ) (ha : a ∈ retained f E) (ho : orientation f E a = -1)
    (B S : ℝ) (hb : 0 < B) (hl : ∀ x y, |deriv f x - deriv f y| ≤ B*|x-y|)
    (hd : ∀ x, f x = 0 → |deriv f x| ≤ S)
    (Z : Finset ℝ) (hZ : ∀ z, z ∈ Z ↔
      z ∈ retained f E ∧ z ∈ Icc a (a+2*π) ∧ orientation f E z = 1) :
    let g := fun s => if Crossing.principal f E s then f s else 0
    let l := fun ε z => if ε = (1:ℝ) then sInf (retained f E ∩ Ioi z) - z
      else z - sSup (retained f E ∩ Iio z)
    let v := fun ε z r => if 0 < r ∧ r < l ε z then ε*g (z+ε*r) else 0
    let s := fun ε z => limUnder (𝓝[>] (0:ℝ)) (fun r => v ε z r/r)
    let M := fun ε z => (∫ r in (0:ℝ)..2*π, (v ε z r - s ε z*r)/r^2) + s ε z*log (2*π)
    (∑ z ∈ Z, (M (-1) z + M 1 z)) ≤
      (∫ x in a..a+2*π, min ((deriv f x)^2/|f x|) (4*B)) + Z.card*(28*S) := by
  intro g l v s M
  have p : Cycle f E a := ⟨⟨⟨hf,hp⟩,hs,he⟩,ha,ho⟩
  have h : Transport f f id := ⟨⟨hf,hp⟩,strictMono_id,Function.surjective_id,fun _ => rfl,
    fun _ => Iff.rfl,fun _ => rfl,fun _ _ => Iff.rfl,fun _ _ => rfl⟩
  have hc := p.realize h
  rw [Set.image_id] at hc
  have c : Control f B a S :=
    ⟨⟨hf,hp⟩,⟨hf.differentiable (by simp),hp,hb,hl⟩,endpoint_zero ha.1,hd⟩
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc.pair_cost c i)
  have hi := (p.moved h).disjoint_sum (capped_nonneg f hb.le)
    (capped_int hf.continuous hb.le (le_add_of_nonneg_right two_pi_pos.le))
  conv_rhs at hsum => rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have H := hsum.trans (add_le_add hi le_rfl)
  rw [show Z = p.up from Finset.ext fun z => (hZ z).trans p.mark.symm, ← Finset.sum_attach,
    ← Fintype.card_coe]
  exact H

end DeGregorio.Local

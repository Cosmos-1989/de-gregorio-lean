module
public import DeGregorio.MixedControl

/-! # Realization of the mixed inequality at every regular time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment Fisher Material Crossing


theorem mass_one (w X : Field) (A : Finset ℝ) (s : ℝ) :
    1 ≤ Closure.combined w X A s :=
  (one_le_pow₀ (mass_ge _) (n:=2)).trans (le_add_of_nonneg_left (activity_nn ..))

variable {w u X : Field} {T c K₀ K₁ a t r : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "J" => exceptional w X T
local notation "R" => scaleAt w X c K₀ K₁
variable (p : Cycle (w 0) (exceptional w X T) a) {V : ℝ → ℝ}

include b

theorem majorant_geometry (ht : t ∈ Ico 0 T) :
    (p.moved (time_frame b ht)).Separation (core (w t) (X t '' J))
      (majorant2 (w t) (X t) p.active) (2*Closure.combined w X p.active t) := by
  have hz : ∀ i ∈ J, w 0 i = 0 := fun i hi => (b.before.isolated b.short hi).1
  have h := time_frame b ht
  have hg := p.guarded h hz
  have he : (∑ i ∈ p.active, aligned (w t) (X t i)) = activity w X p.active t := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    exact aligned_eq h.smooth ((h.roots _).mpr (hz i (p.active_kind i hi)))
  have hu := hg.bound
  rw [he] at hu
  exact { hg with bound := hu.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) two_pos.le) }

theorem profile_bounds (ht : t ∈ Ico 0 T) (hr : current w X c K₀ K₁ t ≤ r)
    {H : ℝ} (hh : 0 ≤ H)
    (hm : ∀ i : p.Index, Boost.MassBound (w t) (X t i) H)
    {ε : ℝ} (he : direction ε) (i : p.Index) :
    Scale.Compact ((p.moved (time_frame b ht)).ray (core (w t) (X t '' J)) ε i)
      r (4*H) (8*π) := by
  have h := time_frame b ht
  let d := p.moved h
  have hf := p.fits h
  obtain ⟨P,hP⟩ := Flux.test_of_smooth h.smooth
  have hp := (masked_test (h.pattern p.toPattern) hP).1
  refine radial h.smooth (hm i) hh he (linear b ht hr (endpoint_zero (p.kept i).1))
    (zero_le_one.trans ((b.current_le ht).1.trans hr))
    (hf.compact he hp i).cont (fun r _ => hf.nonneg he i r)
    (fun s hs => d.ray_right (by linarith only [hs,pi_pos])) (fun s => ?_)
  apply (d.ray_le _ _ _ _).trans
  rw [oriented,oriented,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (core_le ..) (abs_nonneg _)

theorem realized (hv : Controls w X T c K₀ K₁ p.up V) :
    ∃ C, 1 ≤ C ∧ ∀ t, ∀ ht : t ∈ Ico 0 T, ∀ r, current w X c K₀ K₁ t ≤ r →
      Family (p.moved (time_frame b ht)) (core (w t) (X t '' J))
        (majorant2 (w t) (X t) p.active) r C (Closure.combined w X p.active t) (V t) := by
  obtain ⟨C,hc,hm⟩ := ray_gain b p hv
  refine ⟨C,hc,?_⟩
  intro t ht r hr
  have h := time_frame b ht
  have hl := (b.current_le ht).1.trans hr
  have hh := zero_lt_one.trans_le (Closure.one_log hl)
  have hp := zero_lt_one.trans_le hc
  obtain ⟨P,hP⟩ := Flux.test_of_smooth h.smooth
  refine ⟨majorant_geometry b p ht,(masked_test (h.pattern p.toPattern) hP).1.periodic,
    hl,mass_one ..,zero_le_one.trans (hv.one b ht),fun ε he i => ?_⟩
  have hu := profile_bounds b p ht hr (H:=C*L r*√(V t)) (by positivity) (hm t ht r hr) he i
  rwa [show 4*C*L r*√(V t) = 4*(C*L r*√(V t)) by ring]

end DeGregorio.Local

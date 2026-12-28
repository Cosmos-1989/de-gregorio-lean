module
public import DeGregorio.AssignedRate

/-! # Reduction of the full theorem to a static estimate at one regular time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Material Crossing Fisher


variable {w u X : Field} {T c K₀ K₁ a t r : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "J" => exceptional w X T
local notation "R" => scaleAt w X c K₀ K₁
variable (p : Cycle (w 0) (exceptional w X T) a) {V : ℝ → ℝ}

local notation "Y" => current w X c K₀ K₁

/-- The comparison scale can be larger than the instantaneous level.
Only the local term is paid at the instantaneous scale. -/
def Spatial (b : Restart w u X T c K₀ K₁)
    (p : Cycle (w 0) (exceptional w X T) a) (V : ℝ → ℝ) : Prop :=
  ∃ H A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t, ∀ ht : t ∈ Ico 0 T, ∀ r, H ≤ r → Y t ≤ r →
    (p.moved (time_frame b ht)).drift (w t) (core (w t) (X t '' J)) (u t) (X t c) ≤
      A*(Y t*L (Y t)) + B*Closure.error r (Closure.combined w X p.active t) (V t)

theorem differential (he : Spatial b p V) :
    Closure.DifferentialBound R T
      (fun r s => Closure.error r (Closure.combined w X p.active s) (V s))
      (p.functional w X c) := by
  obtain ⟨H,A,B,ha,hb,hd⟩ := he
  refine ⟨H,A,B,ha,hb,fun t ht hr => ?_⟩
  obtain ⟨q⟩ := b.before.segment t ht
  obtain ⟨hi,hh⟩ := p.prefix_rates q rfl b.root
  refine ⟨_,hi,hh,fun s hs => ?_⟩
  have hs' : s ∈ Ico 0 T := ⟨hs.1,hs.2.trans_lt ht.2⟩
  have hy : Y s ≤ R t := running_dominates (b.compact_interval ht).1 hs
  have hv := hd s hs' (R t) hr hy
  rw [p.drift_eq (time_frame b hs')]
  obtain ⟨ho,hl⟩ := b.current_le hs'
  have hm : L (Y s) ≤ L (R s) := add_le_add le_rfl (log_le_log (zero_lt_one.trans_le ho) hl)
  exact hv.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul hl hm (zero_le_one.trans (Closure.one_log ho))
      (zero_le_one.trans (ho.trans hl))) ha) le_rfl)

theorem regularity_of_spatial
    (hs : ∀ {w u X T c K₀ K₁ a}, ∀ b : Restart w u X T c K₀ K₁,
      ∀ p : Cycle (w 0) (exceptional w X T) a, ∀ V,
        Controls w X T c K₀ K₁ p.up V → Spatial b p V) : GlobalRegularity := by
  by_contra hf
  obtain ⟨w,u,X,T,h⟩ := critical_of_failure hf
  obtain ⟨c,_,K₀,K₁,b⟩ := h.restart
  obtain ⟨a,p⟩ := choose_cycle b h
  obtain ⟨V,hv,he⟩ := Closure.payment b p.active_kind (center_kind p)
  exact excludes b p h he (differential b p (hs b p V hv))

end DeGregorio.Local

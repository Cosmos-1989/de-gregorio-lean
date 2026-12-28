module
public import DeGregorio.PeakBound

/-! # Reducing continuation to a bound for the Fisher finite part -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Closure
open Fisher Material Crossing


theorem transfer {w u X : Field} {t U c K₀ K₁ r : ℝ} {f : ℝ → ℝ} (m : Plan f U)
    (he : w 0 = f) (h : Stage w u X t U r) (hr : m.limit ≤ r)
    (hz : w 0 c = 0) (hk : exp 1 ≤ K₀)
    (hc : coefficient (w 0) c (supNorm (deriv (w 0))) ≤ K₁)
    (hv : scaleAt w X c K₀ K₁ t ≤ r) :
    log (K₀+norm3 (w t)) ≤ m.logCost K₀*logSize r ∧
    (∫ s in (0:ℝ)..t, envelope w u s) ≤ m.gain*logSize r := by
  subst f
  exact m.logarithm h hr hz hk hc hv

variable {w u X : Field} {T c K₀ K₁ t : ℝ} (b : Restart w u X T c K₀ K₁)
local notation "R" => scaleAt w X c K₀ K₁

include b

theorem height_bounds (m : Plan (w 0) (startCost u)) (ht : t ∈ Ico 0 T)
    (hr : m.limit ≤ R t) :
    log (K₀+norm3 (w t)) ≤ m.logCost K₀*logSize (R t) ∧
    (∫ s in (0:ℝ)..t, envelope w u s) ≤ m.gain*logSize (R t) := by
  obtain ⟨p⟩ := b.before.segment t ht
  obtain ⟨hz,hc⟩ := constants b p
  have hh := transfer m p.w₀ (b.stage ht p) hr hz b.big hc
    (p.maximum_eq c K₀ K₁ (right_mem_Icc.mpr ht.1)).le
  have he : EqOn (envelope w u) (envelope p.W p.U) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    intro s hs
    rw [envelope,envelope,dx,dx,p.hw s hs,p.hu s hs]
  rw [← p.w_end,intervalIntegral.integral_congr he]
  exact hh

theorem heights : ControlsAtTop R T (fun t => log (K₀+norm3 (w t))) := by
  obtain ⟨m⟩ := plan b.datum (startCost u)
  have hp := zero_le_one.trans ((m.gain_one b.datum).trans (m.logCost_ge b.big))
  exact ⟨m.limit,_,m.large,hp,fun _ ht hr => (height_bounds b m ht hr).1.trans
    (mul_le_mul_of_nonneg_left ((logSize_le_cost (large b ht)).trans (base_le b ht)) hp)⟩

theorem strain : ControlsAtTop R T (fun t => ∫ s in (0:ℝ)..t, envelope w u s) := by
  obtain ⟨m⟩ := plan b.datum (startCost u)
  have hp := zero_le_one.trans (m.gain_one b.datum)
  exact ⟨m.limit,_,m.large,hp,fun _ ht hr => (height_bounds b m ht hr).2.trans
    (mul_le_mul_of_nonneg_left ((logSize_le_cost (large b ht)).trans (base_le b ht)) hp)⟩

theorem mass_square (m : Plan (w 0) (startCost u)) (ht : t ∈ Ico 0 T)
    (hr : m.limit ≤ R t) :
    ∀ s ∈ Icc 0 t, mass (w s)^2 ≤ m.limit*size (R t) := by
  obtain ⟨p⟩ := b.before.segment t ht
  intro s hs
  rw [← p.hw s hs]
  exact use_plan m p.w₀ (b.stage ht p) hr s hs

theorem masses : ControlsAtTop R T (fun t => mass (w t)) := by
  obtain ⟨m⟩ := plan b.datum (startCost u)
  have hp : 0 ≤ m.limit := by linarith only [m.large]
  refine ⟨m.limit,m.limit,m.large,hp,fun t ht hr => ?_⟩
  have hm := mass_square b m ht hr t (right_mem_Icc.mpr ht.1)
  exact ((le_self_pow₀ (mass_ge _) (by decide : 2 ≠ 0)).trans hm).trans
    (mul_le_mul_of_nonneg_left ((size_le_cost (large b ht)).trans (base_le b ht)) hp)

theorem of_information (h : ControlsAtTop R T (info w X c)) : Saved R T := by
  have hk := zero_le_one.trans (k_one (b.level_at (left_mem_Ico.mpr b.before.pos)))
  exact save b ((((constant b 1).add (masses b)).add h).add ((heights b).scale hk))

theorem no_information (h : Critical w u X T) :
    ¬ ControlsAtTop R T (info w X c) := fun hg => h.no_saving b (of_information b hg)

end DeGregorio.Closure

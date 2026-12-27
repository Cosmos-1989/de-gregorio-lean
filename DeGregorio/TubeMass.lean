module
public import DeGregorio.TubeStrip
public import DeGregorio.ShellPhysical

/-! # Testing both sides of a crossing against the periodic ordered dissipation -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Tube
open Ray

open scoped ENNReal

def current (v : ℝ → ℝ) (z t : ℝ) := v (z+t)

theorem out_shift (v : ℝ → ℝ) (z t : ℝ) :
    density (current v z) t = density v (z+t) := by
  have he : outgoing (current v z) t = outgoing v (z+t) := by
    unfold outgoing
    congr 1
    funext b
    rw [current,add_assoc]
  rw [density,density,he]
  rfl

theorem in_shift (v : ℝ → ℝ) (z t : ℝ) :
    density (turn (current v z)) t = incomingDensity v (z-t) := by
  have he : outgoing (turn (current v z)) t = incoming v (z-t) := by
    unfold outgoing incoming
    congr 1
    funext b
    rw [turn,current,neg_neg,← sub_eq_add_neg,sub_add_eq_sub_sub]
  rw [density,incomingDensity,he,Shell.pos,turn,current,← sub_eq_add_neg,Shell.neg]

theorem extract {a γ m p : ℝ} {E : ℝ≥0∞} (ha : 0 < a) (hg : 0 < γ)
    (hp : 0 < p) (he : E ≠ ⊤) (hu : ENNReal.ofReal (γ*a*(m/p)^2*a) ≤ E) :
    m ≤ p*√E.toReal/(a*√γ) := by
  have hl := (ENNReal.ofReal_le_iff_le_toReal he).mp hu
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt hg.le,sq_sqrt ENNReal.toReal_nonneg]
  field_simp at hl
  linarith only [hl]

theorem tested_eq (v : ℝ → ℝ) (z l : ℝ) :
    Shell.testedMass v z l = mass l (Shell.neg (current v z)) +
      mass l (Shell.neg (turn (current v z))) := by
  simp only [Shell.testedMass,Shell.tested,Shell.mass,Shell.pos,Shell.neg,Shell.arm,
    mass,turn,current,neg_one_mul,one_mul,neg_neg]

theorem mass_bound {v : ℝ → ℝ} {z a γ σ l : ℝ} (hp : Function.Periodic v (2*π))
    (he : dissipation v ≠ ⊤) (h : Core (current v z) a γ σ)
    (hw : a ≤ 2*π) (hl : 3*a ≤ l) {n : ℕ} (hn : log (2*l)+1-log a ≤ (n:ℝ)) :
    Shell.testedMass v z l ≤ 2*(price n l*√(dissipation v).toReal/(a*√γ)) := by
  have ha := h.length
  have hg := h.slope
  have hi := price_pos n (show 0 < l by linarith)
  rw [tested_eq,two_mul]
  refine add_le_add (extract ha hg hi he ?_) (extract ha hg hi he ?_)
  · refine le_trans (b:=∫⁻ x in Ioc (0:ℝ) (2*π), density v x) ?_
      (le_add_self)
    refine strip (z:=z) (periodic_out hp) ha hw (by positivity) h.direction ?_
    intro t ht
    rw [← out_shift]
    exact h.density_lower ht hl hn
  · have hs : Moment.direction (-σ) := by
      rcases h.direction with rfl|rfl
      · exact Moment.left
      rw [neg_neg]; exact Moment.right
    refine le_trans (b:=∫⁻ x in Ioc (0:ℝ) (2*π), incomingDensity v x) ?_
      (le_self_add)
    refine strip (z:=z) (periodic_in hp) ha hw (by positivity) hs ?_
    intro t ht
    rw [neg_mul,← sub_eq_add_neg,← in_shift]
    exact h.reverse.density_lower ht hl hn

end DeGregorio.Tube

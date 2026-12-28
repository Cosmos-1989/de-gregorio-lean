module
public import DeGregorio.SignalIntegral
public import DeGregorio.OpenScale

/-! # Uniform constants for finite sums on all sufficiently large levels -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Crossing
open Fisher Material


def Estimate (R : ℝ → ℝ) (T : ℝ) (F P : ℝ → ℝ) :=
  ∃ H B : ℝ, 1024 ≤ H ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T, H ≤ R t →
    IntervalIntegrable F volume 0 t ∧ (∫ s in (0:ℝ)..t, F s) ≤ B*P (R t)

def ActiveEstimate (w X : Field) (T : ℝ) (R P : ℝ → ℝ) :=
  ∀ i ∈ exceptional w X T, Estimate R T (activeSource w X i) P

variable {R F G P Q : ℝ → ℝ} {T : ℝ}

theorem Estimate.increase (h : Estimate R T F P) (hp : ∀ x, 1 ≤ x → P x ≤ Q x) :
    Estimate R T F Q := by
  obtain ⟨H,B,ha,hb,hh⟩ := h
  refine ⟨H,B,ha,hb,fun t ht hr => ⟨(hh t ht hr).1,?_⟩⟩
  exact (hh t ht hr).2.trans (mul_le_mul_of_nonneg_left
    (hp _ (by linarith only [ha,hr])) hb)

theorem Estimate.add (h : Estimate R T F P) (g : Estimate R T G P) :
    Estimate R T (fun t => F t + G t) P := by
  obtain ⟨H,B,ha,hb,hh⟩ := h
  obtain ⟨K,C,hk,hc,he⟩ := g
  refine ⟨max H K,B+C,ha.trans (le_max_left _ _),add_nonneg hb hc,fun t ht hr => ?_⟩
  obtain ⟨hi,h₁⟩ := hh t ht ((le_max_left _ _).trans hr)
  obtain ⟨hj,h₂⟩ := he t ht ((le_max_right _ _).trans hr)
  refine ⟨hi.add hj,?_⟩
  rw [intervalIntegral.integral_add hi hj,add_mul]
  exact add_le_add h₁ h₂

theorem ActiveEstimate.total {w X : Field} {A : Finset ℝ}
    (h : ActiveEstimate w X T R P) (ha : ∀ i ∈ A, i ∈ exceptional w X T) :
    Estimate R T (activity w X A) P := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨1024,0,le_rfl,le_rfl,fun t _ _ => ?_⟩
    simp [activity]
    exact (show IntervalIntegrable (fun _ => (0:ℝ)) volume 0 t from intervalIntegrable_const).congr_uIoo
      (fun _ _ => by simp [activity])
  | @insert i A hi ih =>
    have he := (h i (ha i (Finset.mem_insert_self _ _))).add
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    have hh : activity w X (insert i A) = fun t => activeSource w X i t + activity w X A t := by
      ext t
      rw [activity,Finset.sum_insert hi,activity]
    rwa [hh]

theorem rough_estimate {w u X : Field} {c K₀ K₁ : ℝ} (b : Restart w u X T c K₀ K₁) :
    ActiveEstimate w X T (scaleAt w X c K₀ K₁) roughSize :=
  fun _ hi => b.rough hi

end DeGregorio.Crossing

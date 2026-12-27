module
public import DeGregorio.RowPairing
public import DeGregorio.DensityIdentities

/-!
# A common decomposition for the unsymmetrized kernels

With $h=\log(s/r)$ the corrected logarithm and the odd pole separate.
The two powers and both Jacobians are kept explicit.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory
namespace DeGregorio.Ray

def radial (m : ℕ) (P : ℝ → ℝ) (r s : ℝ) :=
  ((m:ℝ) * reduced P (r/s) + (r/s)^m * r/(s-r)) / r^(2*m+1)

def Matches (m : ℕ) (P : ℝ → ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∀ r s : ℝ, 0 < r → 0 < s → r ≠ s → K r s = radial m P r s

theorem one_matches : Matches 1 (fun x => x) rawOne := by
  intro r s hr hs hn
  have h := sub_ne_zero.mpr hn.symm
  norm_num [rawOne,radial,reduced]
  rw [log_ratio hs, ← neg_sub s r]
  field_simp
  ring

theorem pair_matches : Matches 2 (fun x => x+x^2/2) rawPair := by
  intro r s hr hs hn
  have h := sub_ne_zero.mpr hn.symm
  norm_num [rawPair,radial,reduced]
  rw [log_ratio hs,show log (s/|r-s|) = -log (|r-s|/s) by rw [← log_inv,inv_div]]
  field_simp
  ring

theorem directed_decomp (m : ℕ) (P : ℝ → ℝ) (v t : ℝ) :
    directed m P (v-t) + primitive (v-t) =
      exp (index m*(v-t)) * ((m:ℝ) * reduced P (exp t/exp v) +
        (exp t / exp v)^m * exp t / (exp v - exp t)) := by
  have he : 1 - exp t/exp v = (exp v-exp t)/exp v := by
    field_simp
  rw [directed,oriented,primitive_exp,← index_exp m,neg_sub,exp_sub t v,he,div_div_eq_mul_div]
  rw [show exp (index m*(v-t)) * (exp t/exp v)^m * (exp t/exp v) * exp v =
      exp (index m*(v-t)) * (exp t/exp v)^m * exp t by field_simp]
  ring

theorem radial_factor (m : ℕ) (P : ℝ → ℝ) (v t : ℝ) :
    exp v * radial m P (exp t) (exp v) =
      exp (-(index m*t)) * exp ((1-index m)*v) *
        (directed m P (v-t) + primitive (v-t)) := by
  rw [directed_decomp,radial,← mul_assoc,← exp_add,← exp_add,← exp_natCast_mul,
    show -(index m*t) + (1-index m)*v + index m*(v-t) = v-↑(2*m+1)*t by
      unfold index
      push_cast
      ring,exp_sub]
  ring

theorem Matches.scale {m : ℕ} {P : ℝ → ℝ} {K : ℝ → ℝ → ℝ}
    (hk : Matches m P K) (n : ℝ → ℝ) (t : ℝ) {h : ℝ} (hh : h ≠ 0) :
    let X := transformed (index m) n
    exp (t+h) * (n (exp (t+h)) * K (exp t) (exp (t+h))) =
      exp (-(index m*t)) * (row X (directed m P) t h + X t * primitive h) := by
  have hn : exp t ≠ exp (t+h) := fun he => hh (by linarith [exp_injective he])
  dsimp only
  rw [hk _ _ (exp_pos _) (exp_pos _) hn,mul_left_comm,radial_factor,add_sub_cancel_left]
  unfold row transformed
  ring

end DeGregorio.Ray

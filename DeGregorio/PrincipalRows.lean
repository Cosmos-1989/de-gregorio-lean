module
public import DeGregorio.RaySubstitution
public import DeGregorio.ScaleLipschitz

/-!
# The iterated principal value in the original variables

For each positive outer radius the inner integral has a principal
value. After multiplication by the outer density this value is
absolutely integrable. These are separate conclusions.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Ray

def IsPV (f : ℝ → ℝ) (r y : ℝ) :=
  (∀ᶠ a in 𝓝[>] (0:ℝ), IntegrableOn f (puncture r a)) ∧
    Tendsto (fun a => ∫ s in puncture r a, f s) (𝓝[>] 0) (𝓝 y)

def principal (m : ℕ) (P n : ℝ → ℝ) (r : ℝ) :=
  exp (-(index m * log r)) * response (transformed (index m) n) (directed m P) (log r)

namespace Correction
variable {m : ℕ} {P n : ℝ → ℝ} {K : ℝ → ℝ → ℝ} (c : Correction m P)
  (a : Admissible (index m) n) (hl : UniformLip (transformed (index m) n))
include c a hl

theorem inner_exp (hk : Matches m P K) (t : ℝ) :
    IsPV (fun s => n s * K (exp t) s) (exp t) (principal m P n (exp t)) := by
  let X := transformed (index m) n
  let v := exp (-(index m*t))
  let R := fun h => row X (directed m P) t h + X t * primitive h
  have hi := row_int a.value hl c.directed_meas c.directed_int t
  obtain ⟨hh,ht⟩ := removed_limit hi (X t)
  have hu := relative_width _ (exp_pos t)
  have hs : ∀ᶠ b in 𝓝[>] (0:ℝ),
      IntegrableOn (fun s => n s * K (exp t) s) (puncture (exp t) b) ∧
      (∫ s in puncture (exp t) b, n s * K (exp t) s) =
        v * ∫ h in kept (b/exp t), R h := by
    filter_upwards [self_mem_nhdsWithin,hu.eventually hh] with b hb hR
    have hr : IntegrableOn R (kept (b/exp t)) := hR
    rw [← integral_const_mul]
    exact exp_cut hb (hr.integrable.const_mul _) (fun _ he => hk.scale n t he)
  refine ⟨hs.mono fun _ hb => hb.1,?_⟩
  rw [principal,log_exp]
  exact ((ht.comp hu).const_mul v).congr' (hs.mono fun _ hb => hb.2.symm)

theorem inner (hk : Matches m P K) {r : ℝ} (hr : 0 < r) :
    IsPV (fun s => n s * K r s) r (principal m P n r) := by
  simpa only [exp_log hr] using c.inner_exp a hl hk (log r)

theorem outer :
    IntegrableOn (fun r => n r * principal m P n r) (Ioi 0) ∧
      2 * (∫ r in Ioi (0:ℝ), n r * principal m P n r) =
        -(m:ℝ) * (D (profile (index m) n)).toReal := by
  obtain ⟨hi,he⟩ := c.paired a hl
  have hs (t : ℝ) : exp (0+t) * (n (exp (0+t)) * principal m P n (exp (0+t))) =
      transformed (index m) n t * response (transformed (index m) n) (directed m P) t := by
    rw [zero_add,principal,log_exp,transformed,sub_mul,one_mul,exp_sub,exp_neg]
    ring
  obtain ⟨hj,hq⟩ := exp_row (t := 0) (f := fun r => n r * principal m P n r) hi hs
  exact ⟨hj,by rw [hq]; exact he⟩

end Correction
end DeGregorio.Ray

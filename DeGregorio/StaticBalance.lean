module
public import DeGregorio.Advection

/-!
# The zero mode and the strain equation at a fixed time

Here f = q w − u wₓ is the right-hand side of the vorticity equation.
The zero mode cancels pairwise. Applying H to the other modes gives
the strain equation with the pressure in its original tail form.
-/

@[expose] public section
noncomputable section
open Real
namespace DeGregorio.Fourier

def rhs (u w : ℝ → ℝ) (y : ℝ) := deriv u y * w y - u y * deriv w y
def source (u w : ℝ → ℝ) (z : ℤ × ℤ) := times (deriv u) w z - times u (deriv w) z

variable {u w : ℝ → ℝ} (hu : SmoothDatum u) (hw : SmoothDatum w)
  (hh : Hilbert w (deriv u))
include hu hw

theorem rhs_smooth : SmoothDatum (rhs u w) :=
  ⟨(hu.derivative.1.mul hw.1).sub (hu.1.mul hw.derivative.1),
    (hu.derivative.2.mul hw.2).sub (hu.2.mul hw.derivative.2)⟩

theorem rhs_expansion : Expands (rhs u w) (source u w) :=
  (product hu.derivative hw).sub (product hu hw.derivative)

include hh

private theorem axis (n : ℤ) :
    source u w (n,-n) = 2 * hilbertSymbol n * coeff w n * coeff w (-n) := by
  simp only [source, times, derivative hu, derivative hw, Int.cast_neg]
  have he := hh n
  rw [derivative hu] at he
  linear_combination 2 * coeff w (-n) * he

theorem rhs_zero : coeff (rhs u w) 0 = 0 := by
  rw [(rhs_expansion hu hw).coefficients (rhs_smooth hu hw), group]
  have he (n : ℤ) : source u w (-n,0- -n) = -source u w (n,0-n) := by
    rw [zero_sub, zero_sub, axis hu hw hh, axis hu hw hh, symbol_odd, neg_neg]
    ring
  have ha := (Equiv.neg ℤ).tsum_eq (fun n => source u w (n,0-n))
  change (∑' n, source u w (-n,0- -n)) = ∑' n, source u w (n,0-n) at ha
  simp_rw [he, tsum_neg] at ha
  linear_combination -ha / 2

omit hu hw hh in
private theorem balance_term {u w : ℝ → ℝ} (x : ℝ) (z : ℤ × ℤ) :
    wave (transformed (source u w)) x z =
      wave (transformed (times (deriv u) w)) x z - wave (adv u w) x z -
        wave (times u (deriv (deriv u))) x z := by
  simp only [wave, transformed, source, adv]
  ring

theorem strain_balance {g : ℝ → ℝ} (hg : SmoothDatum g) (hg' : Hilbert (rhs u w) g) (x : ℝ) :
    g x + u x * deriv (deriv u) x =
      (deriv u x ^ 2 - w x ^ 2 + mean w ^ 2) / 2 - Pressure.P u x := by
  have hd := ((rhs_expansion hu hw).hilbert (rhs_smooth hu hw) hg hg').sum x
  have hs := ((square_sum hw hu.derivative hh x).sub (advection_sum hu hw hh x)).sub
    ((product hu hu.derivative.derivative).sum x)
  have he := hd.unique (hs.congr_fun (balance_term x))
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_sub]
  linear_combination he

end DeGregorio.Fourier

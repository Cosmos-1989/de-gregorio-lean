module
public import DeGregorio.CenterCover
public import DeGregorio.MomentEnergy
public import DeGregorio.CoarseTrigger

/-! # Three-halves mass growth at a zero from its two ray energies -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Boost
open Material Fisher Moment


def amplitude (W : ℝ) (n : ℕ) := 1+√W+256*(n:ℝ)
def signal (f : ℝ → ℝ) (z V : ℝ) :=
  ∀ ε, direction ε → (Moment.energy (oriented ε f z)).toReal ≤ V

def MassBound (f : ℝ → ℝ) (z H : ℝ) :=
  ∀ ε, direction ε → ∀ y ∈ Ioc (0:ℝ) (2*π),
    (∫ t in (0:ℝ)..y, |oriented ε f z t|) ≤ H*(y*√y)

variable {f : ℝ → ℝ} {z y W Y R V : ℝ} {n : ℕ}

theorem amplitude_one (W : ℝ) (n : ℕ) : 1 ≤ amplitude W n := by
  unfold amplitude
  linarith only [sqrt_nonneg W,Nat.cast_nonneg (α:=ℝ) n]

theorem factor_bound (hy : y ∈ Ioc (0:ℝ) (2*π)) (hY : 1 ≤ Y) (hr : Y ≤ R)
    (hv : 1 ≤ V) (hf : (Moment.energy f).toReal ≤ V) :
    Pieces.factor f Y y ≤ 128*L R*√V := by
  have hp := zero_lt_one.trans_le hY
  have h₀ := hY.trans hr
  have h₁ := zero_lt_one.trans_le h₀
  have h₂ := zero_lt_one.trans_le hv
  have hu : √y ≤ 3 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [hy.2,pi_lt_four]⟩
  have hx : 1+Y*√y ≤ 4*R := by linarith only [mul_le_mul_of_nonneg_left hu hp.le,hr,h₀]
  have hg := log_le_log (by positivity) hx
  rw [log_mul (by norm_num) h₁.ne'] at hg
  have ht : 1+2*log (1+Y*√y) ≤ 7*L R := by
    unfold L
    linarith only [hg,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),log_nonneg h₀]
  have he : exp 1 ≤ 4 := by
    rw [show (1:ℝ)=1/2+1/2 by norm_num,exp_add]
    exact (mul_le_mul (exp_half le_rfl) (exp_half le_rfl) (exp_pos _).le (by norm_num)).trans (by norm_num)
  have hn : 0 ≤ 1+2*log (1+Y*√y) := add_nonneg zero_le_one
    (mul_nonneg two_pos.le (log_nonneg (le_add_of_nonneg_right (by positivity))))
  have hl : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg h₀)
  have hb : 1 ≤ √V := by rw [le_sqrt zero_le_one h₂.le]; simpa
  have hk := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 3)) ht hn (by norm_num)) (sqrt_le_sqrt hf)
    (sqrt_nonneg _) (by have := zero_lt_one.trans_le hl; positivity)
  change 4+3*exp 1*(1+2*log (1+Y*√y))*√(Moment.energy f).toReal ≤ _
  linarith only [hk,one_le_mul_of_one_le_of_one_le hl hb]

theorem three_halves (hf : SmoothDatum f) (hc : Pieces.AtRoot f z W n)
    (hY : 1 ≤ Y) (hr : Y ≤ R) (hv : Y ≤ V) (he : signal f z V)
    (hl : ∀ x, |f x| ≤ |x-z| * Y) :
    MassBound f z (amplitude W n * L R * √V) := by
  intro ε hε y hy
  have hu : |ε| = 1 := by rcases hε with rfl|rfl <;> norm_num
  have h₁ := hY.trans hv
  have hp := zero_lt_one.trans_le hY
  have h₂ : 1 ≤ L R := le_add_of_nonneg_right (log_nonneg (hY.trans hr))
  obtain ⟨a,b,ha⟩ := hc y ⟨hy.1,by linarith only [hy.2,pi_pos]⟩ ε ε hu hu
  have ht : Pieces.Cover (oriented ε f z) y W a b := ha
  have hg : ∀ r, |oriented ε f z r| ≤ supNorm f := fun r => by
    rw [oriented,abs_mul,hu,one_mul]
    exact supNorm_bound hf.1.continuous hf.2 _
  have hb : ∀ r, 0 ≤ r → |oriented ε f z r| ≤ Y*r := by
    intro r hs
    rw [oriented,abs_mul,hu,one_mul]
    apply (hl _).trans_eq
    rw [add_sub_cancel_left,abs_mul,hu,one_mul,abs_of_nonneg hs,mul_comm]
  have hcont : Continuous (oriented ε f z) := by
    have := hf.1.continuous
    unfold oriented
    fun_prop
  apply (ht.absolute_growth hcont hg hp.le hb).trans
  rw [Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hy.1.le (sqrt_nonneg _))
  have hm := mul_le_mul_of_nonneg_left (factor_bound hy hY hr h₁ (he ε hε))
    (show 0 ≤ 2*(n:ℝ) by positivity)
  have h₃ : √(W*Y) ≤ √W*L R*√V := by
    rw [sqrt_mul ht.size]
    exact mul_le_mul (le_mul_of_one_le_right (sqrt_nonneg W) h₂) (sqrt_le_sqrt hv)
      (sqrt_nonneg _) (by have := zero_lt_one.trans_le h₂; positivity)
  unfold amplitude
  linarith only [hm,h₃,mul_nonneg (zero_le_one.trans h₂) (sqrt_nonneg V)]

end DeGregorio.Boost

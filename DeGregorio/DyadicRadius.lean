module
public import DeGregorio.MaterialBand
public import DeGregorio.Stretching

/-! # Selection of nested label radii -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Material

open scoped Classical

def radius (A : ℝ) (n : ℕ) := A / 2^n

/-- The two tests include equality to allow use at partition endpoints. -/
def Fits (X : Field) (T z cap a : ℝ) :=
  Band X T z (32*a) ∧ dx X T z * a ≤ cap

def index (X : Field) (z A cap T : ℝ) :=
  sInf {n : ℕ | Fits X T z cap (radius A n)}

def width (X : Field) (z A cap T : ℝ) :=
  radius A (index X z A cap T)

variable {w u X : Field} {T z A cap r a : ℝ}

theorem radius_pos (ha : 0 < A) (n : ℕ) : 0 < radius A n := by
  unfold radius
  positivity

theorem radius_half (A : ℝ) (n : ℕ) : radius A (n+1) = radius A n/2 := by
  rw [radius,radius,pow_succ,div_div]

theorem radius_anti (ha : 0 ≤ A) : Antitone (radius A) :=
  fun _ _ h => div_le_div_of_nonneg_left ha (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

theorem radius_le (ha : 0 ≤ A) (n : ℕ) : radius A n ≤ A := by
  simpa only [radius,pow_zero,div_one] using radius_anti ha (Nat.zero_le n)

theorem Fits.smaller (f : Fits X T z cap a) (h : RegularFlow w u X T)
    (hr : 0 ≤ r) (he : r ≤ a) : Fits X T z cap r :=
  ⟨f.1.shrink le_rfl (by positivity) (by linarith),
    (mul_le_mul_of_nonneg_left he (h.jac_pos z).le).trans f.2⟩

theorem Fits.earlier (f : Fits X T z cap a) (e : Expansion w u X T z)
    {t : ℝ} (ht : t ∈ Icc 0 T) : Fits X t z cap a := by
  have ha : 0 ≤ a := by linarith only [f.1.nonneg]
  exact ⟨f.1.shrink ht.2 f.1.nonneg le_rfl,
    (mul_le_mul_of_nonneg_right
      (e.monotone ht (right_mem_Icc.mpr e.flow.time) ht.2) ha).trans f.2⟩

theorem select (h : RegularFlow w u X T) (ha : 0 < A)
    (hr : 0 < r) (f : Fits X T z cap r) :
    Fits X T z cap (width X z A cap T) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (A/r) (show (1:ℝ)<2 by norm_num)
  have he : radius A n ≤ r := by
    unfold radius
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact ((div_lt_iff₀ hr).mp hn).le
  exact Nat.sInf_mem (s := {n : ℕ | Fits X T z cap (radius A n)})
    ⟨n,f.smaller h (radius_pos ha _).le he⟩

theorem index_le {n : ℕ} (hf : Fits X T z cap (radius A n)) :
    index X z A cap T ≤ n :=
  Nat.sInf_le (s := {n : ℕ | Fits X T z cap (radius A n)}) hf

theorem width_lower (h : RegularFlow w u X T) (ha : 0 < A)
    (f : Fits X T z cap r) (hr : r ≤ A) :
    r ≤ 2 * width X z A cap T := by
  unfold width
  generalize he : index X z A cap T = n
  cases n with
  | zero =>
    simp only [radius,pow_zero,div_one]
    linarith
  | succ n =>
    rw [radius_half]
    by_contra! ht
    have hi := index_le (f.smaller h (radius_pos ha n).le (by linarith))
    rw [he] at hi
    omega

theorem transfer_size (h : RegularFlow w u X T) (ha : 0 < A)
    (f : Band X T z r) (hr : r ≤ 32*A) (hd : dx X T z*r ≤ 32*cap) :
    dx X T z*r ≤ 64 * dx X T z * width X z A cap T := by
  have hb : Fits X T z cap (r/32) := by
    refine ⟨?_,by linarith only [hd]⟩
    rw [show 32*(r/32) = r by ring]
    exact f
  have hh := width_lower h ha hb (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh (h.jac_pos z).le]

theorem schedule (e : Expansion w u X T z)
    (hf : Fits X T z cap (width X z A cap T)) (ha : 0 < A) :
    (∀ s ∈ Icc 0 T, Fits X s z cap (width X z A cap s)) ∧
    MonotoneOn (index X z A cap) (Icc 0 T) ∧
    AntitoneOn (width X z A cap) (Icc 0 T) ∧
    (index X z A cap '' Icc 0 T).Finite := by
  have fits (s : ℝ) (hs : s ∈ Icc 0 T) :=
    select (e.flow.shrink hs) ha (radius_pos ha _) (hf.earlier e hs)
  have hm : MonotoneOn (index X z A cap) (Icc 0 T) := by
    intro s hs t ht hst
    exact index_le ((fits t ht).earlier (e.shrink ht) ⟨hs.1,hst⟩)
  refine ⟨fits,hm,fun _ hs _ ht hst => radius_anti ha.le (hm hs ht hst),?_⟩
  apply (finite_Iic (index X z A cap T)).subset
  rintro _ ⟨t,ht,rfl⟩
  exact hm ht (right_mem_Icc.mpr e.flow.time) ht.2

end DeGregorio.Material

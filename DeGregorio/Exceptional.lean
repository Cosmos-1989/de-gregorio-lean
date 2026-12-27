module
public import DeGregorio.Before

/-!
# Exceptional labels

The whole interval of regularity is used in a single bound for a
neighborhood. The bound may depend on the neighborhood. The same
radius from Lemma 3.1 works on every closed initial time interval.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace DeGregorio
open Flat Flow

def locallyBounded (F : Field) (T x : ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ t ∈ Ico 0 T, |F t y| ≤ M

def exceptional (w X : Field) (T : ℝ) :=
  {x | ¬locallyBounded (Flow.trace X w) T x}

theorem exceptional_closed (w X : Field) (T : ℝ) : IsClosed (exceptional w X T) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro x hx
  change ¬¬locallyBounded _ _ _ at hx
  obtain ⟨M,hM⟩ := not_not.mp hx
  filter_upwards [eventually_eventually_nhds.mpr hM] with y hy
  exact fun he => he ⟨M,hy⟩

namespace Before
variable {w u X : Field} {T x : ℝ} (h : Before w u X T) (ht : Short w T)
include h ht

theorem nonzero_local (hx : w 0 x ≠ 0) : locallyBounded (Flow.trace X w) T x := by
  have h₀ := left_mem_Ico.mpr h.pos
  have cw := (h.w_data h₀).1.continuous
  have cq : Continuous (dx u 0) := (h.u_data h₀).derivative.1.continuous
  have cf : ContinuousAt (initialQuotient w u) x :=
    ((((cq.pow 2).add (cw.pow 2)).add continuous_const).continuousAt).div cw.abs.continuousAt
      (abs_ne_zero.mpr hx)
  refine ⟨(initialQuotient w u x + 1) * exp 1, ?_⟩
  filter_upwards [cf.eventually (gt_mem_nhds (lt_add_one _)),
    cw.continuousAt.eventually_ne hx] with y hy hn
  intro t hs
  obtain ⟨p⟩ := h.segment t hs
  have he := p.regular.nonzero_bound (p.short hs.2.le ht) (x := y) (by rwa [p.w₀])
  rw [initialQuotient, p.w_end, p.x_end, p.q₀, p.w₀] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_of_lt hy) (exp_pos _).le)

theorem low_local {s : ℝ} (hs : s ∈ Ico 0 T)
    (hq : dx u s (X s x) ≤ 2 * K w) : locallyBounded (Flow.trace X w) T x := by
  obtain ⟨M,hM⟩ := h.compact_bound hs
  have hn : 0 ≤ M := (abs_nonneg _).trans (hM s (right_mem_Icc.mpr hs.1) 0)
  have hc : Continuous (fun y => dx u s (X s y)) :=
    (h.u_data hs).derivative.1.continuous.comp (h.label_data hs)
  have hk : 1 ≤ K w := threshold_bound _
  have hp : dx u s (X s x) < 3 * K w := by linarith
  refine ⟨M * exp 1, ?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hp)] with y hy
  intro t ht'
  rcases le_total t s with hts|hst
  · exact (hM t ⟨ht'.1, hts⟩ _).trans
      (le_mul_of_one_le_right hn (one_le_exp_iff.mpr zero_le_one))
  obtain ⟨p⟩ := h.segment t ht'
  have hm : s ∈ Icc 0 t := ⟨hs.1,hst⟩
  have he := p.regular.amplification (p.short ht'.2.le ht) hm (x := y)
    (by rw [dx, p.hu s hm, p.hx s hm, p.k_eq]; exact le_of_lt hy)
  rw [p.w_end, p.x_end, p.hw s hm, p.hx s hm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (hM s (right_mem_Icc.mpr hs.1) _) (exp_pos _).le)

theorem exceptional_high (hx : x ∈ exceptional w X T) {s : ℝ} (hs : s ∈ Ico 0 T) :
    2 * K w < dx u s (X s x) := lt_of_not_ge fun hn => hx (h.low_local ht hs hn)

theorem exceptional_zero (hx : x ∈ exceptional w X T) : w 0 x = 0 :=
  Classical.byContradiction fun hn => hx (h.nonzero_local ht hn)

theorem exceptional_nonflat (hx : x ∈ exceptional w X T) : ¬Vanishes (w 0) x := by
  intro hf
  obtain ⟨L,hL,B,hB,hr⟩ := uniform_expansion (w 0) (dx u 0)
  refine hx ⟨max (supNorm (w 0)) B * exp 1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hL.1] with y hy
  intro t hs
  obtain ⟨p⟩ := h.segment t hs
  have hq : high u X x t (2 * K w) :=
    fun s h' => (h.exceptional_high ht hx ⟨h'.1,h'.2.trans_lt hs.2⟩).le
  have he := p.regular.near_flat (x := y) (p.short hs.2.le ht) hL.2 hB
    (by rwa [p.w₀, p.q₀]) (by rwa [p.w₀]) (p.high_at hq) (by
      rw [Metric.mem_ball, Real.dist_eq] at hy
      exact hy.le)
  rw [p.w_end, p.x_end, p.w₀] at he
  exact he

end Before
end DeGregorio

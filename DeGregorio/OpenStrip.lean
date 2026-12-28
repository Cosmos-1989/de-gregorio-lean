module
public import DeGregorio.SmoothCutoff
public import DeGregorio.Uniqueness

/-! # Restriction to a segment inside the time domain

Assume smoothness only on the open strip, with no boundary data, bounds
or smooth representatives given. A time cutoff supplies representatives
for the two-sided energy argument on each compact segment. -/

@[expose] public section
noncomputable section
open Real Set Filter Topology
open scoped ContDiff
namespace DeGregorio.Gauge

variable {J : Set ℝ} {T : ℝ}

theorem segment_window (ho : IsOpen J) (hj : OrdConnected J) (h₀ : 0 ∈ J) (ht : T ∈ J) :
    ∃ a b : ℝ, a < min 0 T ∧ max 0 T < b ∧ Icc a b ⊆ J := by
  have hin : uIcc 0 T ⊆ J := hj.uIcc_subset h₀ ht
  have hle : min 0 T ≤ max 0 T := min_le_max
  obtain ⟨c,d,hc,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hin (left_mem_Icc.mpr hle)))
  obtain ⟨e,g,hg,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds (hin (right_mem_Icc.mpr hle)))
  obtain ⟨a,ha,ha'⟩ := exists_between hc.1
  obtain ⟨b,hb,hb'⟩ := exists_between hg.2
  exact ⟨a,b,ha',hb,hj.out (hs ⟨ha,ha'.trans hc.2⟩) (hr ⟨hg.1.trans hb,hb'⟩)⟩

theorem retract_segment (ho : IsOpen J) (hj : OrdConnected J) (h₀ : 0 ∈ J) (ht : T ∈ J) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ t, c t ∈ J) ∧ ∀ t ∈ uIcc 0 T, c =ᶠ[𝓝 t] id := by
  obtain ⟨a,b,ha,hb,hsub⟩ := segment_window ho hj h₀ ht
  have hle : min 0 T ≤ max 0 T := min_le_max
  let m := (a+b)/2
  let S := (b-a)/2
  have hs : max (m-min 0 T) (max 0 T-m) < S := by
    rw [max_lt_iff]
    unfold m S
    constructor <;> linarith
  obtain ⟨r,hr,hr'⟩ := exists_between hs
  rw [max_lt_iff] at hr
  obtain ⟨d,hd,hmem,hid⟩ := Galerkin.clamp (show 0 < r by linarith [hr.1,hr.2]) hr'
  refine ⟨fun s => d (s-m)+m, (hd.comp (contDiff_id.sub contDiff_const)).add contDiff_const,
    fun s => hsub ?_,?_⟩
  · obtain ⟨hl,hu⟩ := hmem (s-m)
    unfold m S at *
    constructor <;> linarith
  · intro t h
    have ht' : t-m ∈ Icc (-r) r := by
      change min 0 T ≤ t ∧ t ≤ max 0 T at h
      constructor <;> linarith [hr.1,hr.2,h.1,h.2]
    have hy : Tendsto (fun s => s-m) (𝓝 t) (𝓝 (t-m)) :=
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [hy.eventually (hid _ ht')] with s he
    exact (congrArg (· + m) he).trans (sub_add_cancel s m)

/-- No velocity normalization is assumed on the open strip. -/
structure OnStrip (J : Set ℝ) (w u : Field) : Prop where
  hw : ContDiffOn ℝ ∞ (Function.uncurry w) (J ×ˢ univ)
  hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ univ)
  pw : ∀ t ∈ J, Function.Periodic (w t) (2*π)
  pu : ∀ t ∈ J, Function.Periodic (u t) (2*π)
  strain : ∀ t ∈ J, Hilbert (w t) (dx u t)
  equation : ∀ t ∈ J, ∀ x, material u w t x = dx u t x*w t x

theorem representatives {w u : Field} (h : OnStrip J w u)
    (ho : IsOpen J) (hj : OrdConnected J) (h₀ : 0 ∈ J) (ht : T ∈ J) :
    ∃ v r, (∀ t ∈ uIcc 0 T, EvolvesAt v r t) ∧ EqOn v w (uIcc 0 T) ∧ EqOn r u (uIcc 0 T) := by
  obtain ⟨c,hc,hm,he⟩ := retract_segment ho hj h₀ ht
  have H : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (c p.1,p.2)) :=
    (hc.comp contDiff_fst).prodMk contDiff_snd
  have hI (p : ℝ × ℝ) : (c p.1,p.2) ∈ J ×ˢ (univ : Set ℝ) := ⟨hm _,mem_univ _⟩
  refine ⟨w ∘ c,u ∘ c,?_,fun t hh => congrArg w (he t hh).eq_of_nhds,
    fun t hh => congrArg u (he t hh).eq_of_nhds⟩
  intro t hh
  refine ⟨h.hw.comp_contDiff H hI,h.hu.comp_contDiff H hI,fun s => h.pw _ (hm s),
    fun s => h.pu _ (hm s),Eventually.of_forall fun s => h.strain _ (hm s),?_⟩
  intro x
  have hd : dt (w ∘ c) t x = dt w t x :=
    (show (fun s => w (c s) x) =ᶠ[𝓝 t] fun s => w s x from
      (he t hh).mono fun _ h' => congrArg (fun a => w a x) h').deriv_eq
  have hct : c t = t := (he t hh).eq_of_nhds
  simp only [material,hd,dx,Function.comp_apply,hct]
  exact h.equation t (hj.uIcc_subset h₀ ht hh) x

end DeGregorio.Gauge

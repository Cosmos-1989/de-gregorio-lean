module
public import DeGregorio.Gluing

/-! # Restarting at an interior time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Patch

open scoped ContDiff

def translate (a : ℝ) (w : Field) : Field := fun t => w (a+t)

theorem smooth_translate {w : Field} (hw : Smooth w) (a : ℝ) : Smooth (translate a w) :=
  ContDiff.comp (f:=fun p : ℝ × ℝ => (a+p.1,p.2)) hw
    ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)

theorem time_translate {w : Field} (hw : Smooth w) (a t x : ℝ) :
    dt (translate a w) t x = dt w (a+t) x := by
  have hd := (hw.time_deriv (a+t) x).comp t ((hasDerivAt_id' t).const_add a)
  rw [mul_one] at hd
  exact hd.deriv

theorem evolve_translate {w u : Field} {a t : ℝ} (h : EvolvesAt w u (a+t)) :
    EvolvesAt (translate a w) (translate a u) t := by
  refine ⟨smooth_translate h.hw a,smooth_translate h.hu a,
    fun s => h.pw (a+s),fun s => h.pu (a+s),?_,?_⟩
  · have hc : Tendsto (fun s => a+s) (𝓝 t) (𝓝 (a+t)) :=
      (continuous_const.add continuous_id).continuousAt
    exact hc.eventually h.strain
  · intro x
    rw [material,time_translate h.hw]
    exact h.equation x

variable {f : ℝ → ℝ}

def recenter (p : Patch f) {a : ℝ} (ha : p.covers a) : Patch (p.w a) where
  w := translate a p.w
  u := translate a p.u
  left := p.left-a
  right := p.right-a
  around := ⟨sub_neg.mpr ha.1,sub_pos.mpr ha.2⟩
  initial := by rw [translate,add_zero]
  valid := fun t ht => evolve_translate (p.valid (a+t)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩)
  normalized := fun t ht => p.normalized (a+t)
    ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem recenter_mem (p : Patch f) {a : ℝ} (ha : p.covers a) (t : ℝ) :
    (p.recenter ha).covers t ↔ p.covers (a+t) := by
  change p.left-a < t ∧ t < p.right-a ↔ p.left < a+t ∧ a+t < p.right
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith

theorem contact (p : Patch f) {a : ℝ} (ha : p.covers a) (q : Patch (p.w a)) :
    ∀ᶠ s in 𝓝 a, p.w s = translate (-a) q.w s ∧ p.u s = translate (-a) q.u s := by
  have hc : Tendsto (fun s => -a+s) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun s => -a+s) from
      continuous_const.add continuous_id).tendsto a
  filter_upwards [isOpen_Ioo.mem_nhds (show a ∈ Ioo p.left p.right from ha),
    hc.eventually (isOpen_Ioo.mem_nhds q.around)] with s hs hq
  have e := (p.recenter ha).agree q ((p.recenter_mem ha (-a+s)).mpr (by simpa [covers] using hs)) hq
  simpa [recenter,translate] using e

end DeGregorio.Patch

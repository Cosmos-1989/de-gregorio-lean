module
public import DeGregorio.Recenter

/-! # Joining two regular patches at an interior time -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Patch

def splice (a : ℝ) (w v : Field) : Field :=
  fun s => if s ≤ a then w s else translate (-a) v s

variable {a t : ℝ} {w u v r : Field}

theorem left_of (h : ∀ᶠ s in 𝓝 a, w s = translate (-a) v s) (ht : t ≤ a) :
    splice a w v =ᶠ[𝓝 t] w := by
  rcases ht.eq_or_lt with rfl|hl
  · filter_upwards [h] with s hs
    simp only [splice,hs,ite_self]
  · filter_upwards [gt_mem_nhds hl] with s hs
    exact ite_eq_left (show s ≤ a from le_of_lt hs)

theorem right_of (ht : a < t) : splice a w v =ᶠ[𝓝 t] translate (-a) v := by
  filter_upwards [lt_mem_nhds ht] with s hs
  exact ite_eq_right (show ¬ s ≤ a from not_le.mpr hs)

theorem smooth_splice (h : ∀ᶠ s in 𝓝 a, w s = translate (-a) v s)
    (hw : Smooth w) (hv : Smooth v) : Smooth (splice a w v) := by
  apply smooth_local
  intro s
  rcases le_or_gt s a with hl|hr
  · exact ⟨_,hw,left_of h hl⟩
  · exact ⟨_,smooth_translate hv _,right_of hr⟩

theorem periodic_splice (a : ℝ) (hw : Periodic w) (hv : Periodic v) :
    Periodic (splice a w v) := by
  intro t
  unfold splice
  split
  · exact hw t
  · exact hv _

theorem evolve_local (h : EvolvesAt w u t) (hv : Smooth v) (hr : Smooth r)
    (pv : Periodic v) (pr : Periodic r) (ev : v =ᶠ[𝓝 t] w) (er : r =ᶠ[𝓝 t] u) :
    EvolvesAt v r t := by
  refine ⟨hv,hr,pv,pr,?_,?_⟩
  · filter_upwards [ev,er,h.strain] with s es et hs
    unfold dx at *
    rwa [es,et]
  intro x
  have d : dt v t x = dt w t x :=
    (show (fun s => v s x) =ᶠ[𝓝 t] fun s => w s x from
      ev.mono fun _ hs => congrFun hs x).deriv_eq
  rw [material,d,dx,dx,ev.eq_of_nhds,er.eq_of_nhds]
  exact h.equation x

variable {f : ℝ → ℝ} (p : Patch f) (ha : p.covers a) (q : Patch (p.w a))
include ha

theorem splice_valid {t : ℝ} (ht : t ∈ Ioo p.left (a+q.right)) :
    EvolvesAt (splice a p.w q.w) (splice a p.u q.u) t ∧
      (∫ x in (0:ℝ)..2*π, splice a p.u q.u t x) = 0 := by
  have hp := p.valid a ha
  have hq := q.valid 0 q.around
  have ew := (p.contact ha q).mono (fun _ he => he.1)
  have eu := (p.contact ha q).mono (fun _ he => he.2)
  have hw := smooth_splice ew hp.hw hq.hw
  have hu := smooth_splice eu hp.hu hq.hu
  have pw := periodic_splice a hp.pw hq.pw
  have pu := periodic_splice a hp.pu hq.pu
  rcases le_or_gt t a with hl|hr
  · have et : p.covers t := ⟨ht.1,hl.trans_lt ha.2⟩
    refine ⟨evolve_local (p.valid t et) hw hu pw pu (left_of ew hl) (left_of eu hl),?_⟩
    rw [(left_of eu hl).eq_of_nhds]
    exact p.normalized t et
  · have et : q.covers (-a+t) := ⟨by linarith [q.around.1],by linarith [ht.2]⟩
    refine ⟨evolve_local (evolve_translate (q.valid (-a+t) et)) hw hu pw pu
      (right_of hr) (right_of hr),?_⟩
    rw [(right_of (w:=p.u) (v:=q.u) hr).eq_of_nhds]
    exact q.normalized _ et

def join (hp : p.covers a) (h₀ : 0 ≤ a) : Patch f where
  w := splice a p.w q.w
  u := splice a p.u q.u
  left := p.left
  right := a+q.right
  around := ⟨p.around.1,add_pos_of_nonneg_of_pos h₀ q.around.2⟩
  initial := by rw [splice,ite_eq_left h₀,p.initial]
  valid := fun _ ht => (p.splice_valid hp q ht).1
  normalized := fun _ ht => (p.splice_valid hp q ht).2

end DeGregorio.Patch

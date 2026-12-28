module
public import DeGregorio.PeriodicHilbert
public import DeGregorio.BoundaryFlux
public import DeGregorio.TimeIntegral

/-! # Continuity of the Hilbert transform on smooth families -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Operators
open Line Fourier

open scoped ContDiff

/-- Apply the periodic Hilbert transform at each time, without presupposing
any time regularity of the result. -/
def strain (w : Field) : Field := fun t => periodicH (w t)

theorem realizes {f : ℝ → ℝ} (h : SmoothDatum f) :
    Continuous (periodicH f) ∧ Function.Periodic (periodicH f) (2*π) ∧
    Hilbert f (periodicH f) := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth h
  exact ⟨ht.periodicH_cont,ht.periodicH_periodic,ht.periodicH_hilbert⟩

def size (f : ℝ → ℝ) := max (supNorm f) (supNorm (deriv f))

def cost (P : ℝ) := |π⁻¹| * (tailCost P + 2*P)

theorem bound {f : ℝ → ℝ} (hf : SmoothDatum f) (x : ℝ) :
    |periodicH f x| ≤ cost (size f) := by
  have hb (s : ℝ) : |f s| ≤ size f :=
    (supNorm_bound hf.1.continuous hf.2 s).trans (le_max_left _ _)
  have h : Flux.Test f (size f) :=
    ⟨hf.1.continuous,hf.2,(abs_nonneg _).trans (hb 0),hb,
      Flux.lip_of_deriv (contDiff_infty_iff_deriv.mp hf.1).1
        (fun s => (supNorm_bound hf.derivative.1.continuous hf.derivative.2 s).trans
          (le_max_right _ _))⟩
  rw [periodicH,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.transform_bound x) (abs_nonneg _)

theorem difference {f g : ℝ → ℝ} (hf : SmoothDatum f) (hg : SmoothDatum g) :
    (fun x => periodicH f x - periodicH g x) = periodicH (fun x => f x - g x) := by
  obtain ⟨_,ht⟩ := Flux.test_of_smooth (hf.sub hg)
  obtain ⟨cf,pf,df⟩ := realizes hf
  obtain ⟨cg,pg,dg⟩ := realizes hg
  exact ht.identify (cf.sub cg) (pf.sub pg)
    (df.sub dg hf.1.continuous cf hg.1.continuous cg)

theorem zero_size (f : ℝ → ℝ) : size (fun x => f x - f x) = 0 := by
  have hz : supNorm (fun _ => 0) = 0 := by
    have e : (fun _ : ℝ => |(0:ℝ)|) '' Icc 0 (2*π) = {0} := by
      ext y
      constructor
      · rintro ⟨_,_,rfl⟩
        simp
      · intro hy
        exact ⟨0,left_mem_Icc.mpr two_pi_pos.le,abs_zero.trans (mem_singleton_iff.mp hy).symm⟩
    rw [supNorm,e,csSup_singleton]
  simp only [size,sub_self,hz,deriv_const',max_self]

variable {w : Field} (h : Smooth w) (p : Periodic w)
include h

theorem continuous_size : Continuous (fun t => size (w t)) :=
  (continuous_supNorm h).max (continuous_supNorm h.space_smooth)

include p

theorem continuous_strain : Continuous (Function.uncurry (strain w)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let d : Field := fun t x => w t x - w z.1 x
  have hd : Smooth d :=
    h.minus (g:=fun _ => w z.1) ((h.space z.1).comp contDiff_snd)
  have hc : Continuous (fun t => cost (size (d t))) := by
    have hs := continuous_size hd
    unfold cost tailCost
    fun_prop
  have ht := (hc.comp (continuous_fst (Y:=ℝ))).tendsto z
  change Tendsto (fun a : ℝ × ℝ => cost (size (d a.1))) (𝓝 z) (𝓝 (cost (size (d z.1)))) at ht
  rw [show size (d z.1) = 0 from zero_size _,show cost 0 = 0 by simp [cost,tailCost]] at ht
  have hw (t : ℝ) : SmoothDatum (w t) := ⟨h.space t,p t⟩
  have e : Tendsto (fun a : ℝ × ℝ => strain w a.1 a.2 - strain w z.1 a.2) (𝓝 z) (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards with a
    rw [Real.norm_eq_abs]
    change |(fun x => periodicH (w a.1) x - periodicH (w z.1) x) a.2| ≤ _
    rw [difference (hw a.1) (hw z.1)]
    exact bound ((hw a.1).sub (hw z.1)) _
  have c : Continuous (fun a : ℝ × ℝ => strain w z.1 a.2) :=
    (realizes (hw z.1)).1.comp continuous_snd
  change Tendsto (fun a : ℝ × ℝ => strain w a.1 a.2) (𝓝 z) (𝓝 (strain w z.1 z.2))
  simpa only [zero_add,sub_add_cancel] using e.add (c.tendsto z)

end DeGregorio.Operators

module
public import DeGregorio.PacketBound

/-! # Time variation of each assigned finite part, including the boundary flux -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Local
open Moment


namespace Cycle

variable {w u X : Field} {ε a T t r : ℝ} {E : Set ℝ}
    (p : Cycle (w 0) E a) (h : RegularFlow w u X T) (he : Moment.direction ε)

variable (i : p.Index)
local notation "v" => p.arm w X ε i
local notation "φ" => path ε X (i:ℝ)
local notation "J" => stretch ε X (i:ℝ)
local notation "U" => speed ε u X (i:ℝ)
include h he

theorem variation :
    ∃ C, Variation (fun t => change (v 0) (φ t) (J t))
      (fun t => influx (v t) (U t) (φ t) (J t)) T (2*π) C := by
  obtain ⟨C,hc⟩ := p.uniform_influx h he i
  refine ⟨C,two_pi_pos,?_,fun t ht => (p.reparam (h.shrink ht) he i).spatial.mono
    (fun _ hr => hr.1),fun t ht => p.influx_space (h.shrink ht) he i,
    fun _ hr => p.influx_time h he i hr.1,hc,
    fun _ ht _ hr => (p.packet_rate (h.shrink ht) he i hr.1).hasDerivWithinAt⟩
  intro r _
  simp only [change,packet,raw,path_init h he,stretch,h.initial_jets.1,div_pow,one_pow]
  ring

theorem rate_formula :
    rate (v T) (U T) = slope (v 0)*dx u T (X T i) +
      ∫ r in Ioc 0 (2*π), influx (v T) (U T) (φ T) (J T) r := by
  have ha := p.reparam h he i
  have hs := ha.substitute (fun r => 2*work (v T) (U T) r) 0
  rw [ha.zero,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le two_pi_pos.le] at hs
  have hd : deriv (U T) 0 = dx u T (X T i) := by
    simpa only [ha.zero,mul_zero,add_zero] using local_strain h he i 0
  rw [rate,ha.slope_eq,hd,← hs]
  rfl

theorem rate_cont : ContinuousOn (fun t => rate (v t) (U t)) (Icc 0 T) := by
  obtain ⟨_,hv⟩ := p.variation h he i
  have hs : Continuous (fun t => dx u t (X t i)) :=
    (show Continuous (Function.uncurry (dx u)) from h.final.hu.space_smooth.continuous).comp
      (continuous_id.prodMk (h.final.smooth.time _).continuous)
  exact ((hs.const_mul (slope (v 0))).continuousOn.add hv.cont).congr
    (fun _ ht => p.rate_formula (h.shrink ht) he i)

theorem moment_rate (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => moment (v s)) (rate (v t) (U t)) (Icc 0 T) t := by
  obtain ⟨_,hv⟩ := p.variation h he i
  have hx (s : ℝ) (hs : s ∈ Icc 0 T) := (p.reparam (h.shrink hs) he i).increment (hv.finite hs)
  have hh := h.shrink ht
  rw [p.rate_formula hh he i]
  have hd := ((stretch_log hh he i).const_mul (slope (v 0))).const_add (moment (v 0))
  exact (hd.hasDerivWithinAt.add (hv.derivative ht)).congr hx (hx t ht)

end Cycle
end DeGregorio.Local

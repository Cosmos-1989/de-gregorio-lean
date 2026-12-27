module
public import DeGregorio.MovingMoment

/-! # Recombining two absolutely integrable orientations on the real line -/

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
namespace DeGregorio.Moment

theorem split_line {g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hp : IntegrableOn g (Ioi a)) (hn : IntegrableOn (fun r => g (-r)) (Ioi a)) :
    IntegrableOn g {x | a < |x|} ∧
      (∫ r in Ioi a, g r) + (∫ r in Ioi a, g (-r)) =
        ∫ x in {x | a < |x|}, g x := by
  have hq : IntegrableOn g (Iio (-a)) := by
    have hm : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage hm,
      show (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-a) = Ioi a by ext; simp]
    exact hn
  have hs : {x | a < |x|} = Ioi a ∪ Iio (-a) := by
    ext x
    simp only [mem_ofPred,lt_abs,mem_union,mem_Ioi,mem_Iio,lt_neg]
  have hd : Disjoint (Ioi a) (Iio (-a)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact (not_lt.mpr (neg_le_self ha)) ((mem_Ioi.mp hx).trans (mem_Iio.mp hy))
  rw [hs,integrableOn_union,setIntegral_union hd measurableSet_Iio hp hq,
    integral_comp_neg_Ioi,integral_Iic_eq_integral_Iio]
  exact ⟨⟨hp,hq⟩,rfl⟩

theorem combine {g : ℝ → ℝ}
    (hp : IntegrableOn g (Ioi 0)) (hn : IntegrableOn (fun r => g (-r)) (Ioi 0)) :
    Integrable g ∧ (∫ r in Ioi (0:ℝ), g r) + (∫ r in Ioi (0:ℝ), g (-r)) = ∫ x, g x := by
  have hv := split_line le_rfl hp hn
  have he : {x : ℝ | 0 < |x|} =ᵐ[volume] (univ : Set ℝ) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with x hx
    exact ⟨fun _ => mem_univ _,fun _ => abs_pos.mpr hx⟩
  rw [integrableOn_congr_set_ae he,integrableOn_univ,
    setIntegral_congr_set he,setIntegral_univ] at hv
  exact hv

def signed (f : ℝ → ℝ) (z x : ℝ) := sign x * f (z+x) / x^2

def bracket (f u : ℝ → ℝ) (z x : ℝ) :=
  signed f z x * (deriv u (z+x) - (u (z+x)-u z)/x)

variable {f u : ℝ → ℝ} {ε z r : ℝ}

theorem signed_eq (h : direction ε) (hr : 0 < r) :
    signed f z (ε*r) = oriented ε f z r / r^2 := by
  rcases h with rfl | rfl
  · rw [signed,oriented,one_mul r,sign_of_pos hr]
  rw [signed,oriented,neg_one_mul r,sign_of_neg (neg_lt_zero.mpr hr),neg_sq]

theorem bracket_eq (hu : SmoothDatum u) (h : direction ε) (hr : 0 < r) :
    bracket f u z (ε*r) = work (oriented ε f z) (relative ε u z) r := by
  rw [bracket,signed_eq h hr,oriented,work_oriented h hu]

theorem turns {g : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hi : ∀ ε, direction ε → IntegrableOn (G ε) (Ioi a))
    (he : ∀ ε, direction ε → ∀ r, 0 < r → g (ε*r) = G ε r) :
    IntegrableOn g (Ioi a) ∧ IntegrableOn (fun r => g (-r)) (Ioi a) ∧
      (∫ r in Ioi a, G 1 r) = (∫ r in Ioi a, g r) ∧
      (∫ r in Ioi a, G (-1) r) = (∫ r in Ioi a, g (-r)) := by
  have hp : EqOn (G 1) g (Ioi a) := by
    intro x hx
    simpa only [one_mul] using (he 1 right x (ha.trans_lt hx)).symm
  have hn : EqOn (G (-1)) (fun r => g (-r)) (Ioi a) := by
    intro x hx
    simpa only [neg_one_mul] using (he (-1) left x (ha.trans_lt hx)).symm
  exact ⟨(hi 1 right).congr_fun hp measurableSet_Ioi,
    (hi (-1) left).congr_fun hn measurableSet_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hp, setIntegral_congr_fun measurableSet_Ioi hn⟩

theorem bracket_int (hf : SmoothDatum f) (hu : SmoothDatum u) (hz : f z = 0) :
    Integrable (bracket f u z) ∧
      (∫ r in Ioi (0:ℝ), work (oriented 1 f z) (relative 1 u z) r) +
      (∫ r in Ioi (0:ℝ), work (oriented (-1) f z) (relative (-1) u z) r) =
        ∫ x, bracket f u z x := by
  obtain ⟨hp,hn,he,hg⟩ := turns (a := 0) (g := bracket f u z)
    (G := fun ε => work (oriented ε f z) (relative ε u z)) le_rfl
    (fun _ h => work_int (oriented_data h hf z) (relative_data h hu z)
      (oriented_zero hz) (relative_zero _ _)) (fun _ h _ hr => bracket_eq hu h hr)
  rw [he,hg]
  exact combine hp hn

end DeGregorio.Moment

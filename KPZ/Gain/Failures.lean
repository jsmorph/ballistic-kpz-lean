module

public import KPZ.Gain.Rare

@[expose] public section

namespace KPZ.Gain

open MeasureTheory ProbabilityTheory Filter Real
open Response Response.Coordinates
open scoped ENNReal NNReal
noncomputable section

variable {n N M : ℕ} {K : Type} {s : ℝ≥0}

open Range Fields Calibration Barrier
open CurvatureVariance.Infra.Entropy

variable {L T : ℕ} {P : Partition s K} {u δ α : ℝ}
open MarkedRows
open scoped BigOperators
variable {C : ℝ} {i : Fin n} {k : K}

namespace Coding

variable (c : Coding P N u δ α) (q : Selection s n C)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F G : Ω → Sample n} {ε : ℝ}

def failed (F G : Ω → Sample n) (m : ℕ) (i : Fin n) :=
  {ω | G ω i ∉ c.good (P.tag (q.center i m (F ω)))}

theorem failed_measurable (hF : Measurable F) (hG : Measurable G) (m : ℕ) (i : Fin n) :
    MeasurableSet (c.failed q F G m i) := by
  have he : c.failed q F G m i = ⋃ z : ℤ, {ω | q.center i m (F ω) = z} ∩
      {ω | G ω i ∈ (c.good (P.tag z))ᶜ} := by
    ext ω
    simp [failed]
  rw [he]
  exact MeasurableSet.iUnion fun z =>
    (((q.center_measurable i m).comp hF) (measurableSet_singleton z)).inter
      (((measurable_pi_apply i).comp hG) (c.measurable _).compl)

theorem failure_bound (hs : 2 ≤ spatialWidth s)
    (hc : ∀ x y, x / size s = y / size s → P.tag x = P.tag y)
    (hε : 0 < ε) (hr : Rare ε δ) (m : ℕ)
    (hF : MeasurePreserving F μ (grid s n)) (hG : MeasurePreserving G μ (grid s n)) :
    ∑ i, μ.real (c.failed q F G m i) ≤ ε*(1+3*C)*n := by
  classical
  let E (z : ℤ) := (c.good (P.tag (z*size s+column s m)))ᶜ
  obtain ⟨Z,hi,he,hz⟩ := hr s n E (fun _ => (c.measurable _).compl) (fun _ => c.rare _)
  have hh : AEStronglyMeasurable Z (μ.map G) := hG.map_eq.symm ▸ hi.aestronglyMeasurable
  have hg := integral_map hG.measurable.aemeasurable hh
  rw [hG.map_eq] at hg
  have hz' := hG.integrable_comp_of_integrable hi
  have hf := hF.integrable_comp_of_integrable q.length_integrable
  refine (count_bound _ (c.failed_measurable q hF.measurable hG.measurable m)
    (hz'.add (hf.const_mul (ε*3))) ?_).trans ?_
  · filter_upwards [hF.quasiMeasurePreserving.ae q.chosen,hG.quasiMeasurePreserving.ae hz]
      with ω hx hω
    have hb := (hω (fun j => q.x (F ω) j / size s) (by simp [hx.start])).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.variation hs) hε.le))
    simp only [Pi.add_apply,Function.comp_apply,Selection.length,mul_assoc]
    simp only [E,← tag_column hs hc,Set.indicator,Set.mem_compl_iff,Pi.one_apply,
      Finset.sum_boole] at hb
    refine le_trans ?_ hb
    apply le_of_eq
    congr 2
    apply Finset.filter_congr
    intro i _
    rfl
  simp only [Pi.add_apply]
  rw [integral_add hz' (hf.const_mul _),integral_const_mul]
  have hm : Measurable q.length := Finset.measurable_fun_sum _ (fun i _ => q.mr i)
  simp only [Function.comp_apply,hg.symm,integral_preserving hF hm]
  linarith only [he,mul_le_mul_of_nonneg_left q.length_mean hε.le]

end Coding

end
end KPZ.Gain

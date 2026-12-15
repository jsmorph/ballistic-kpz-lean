module

public import KPZ.Horizon.Stationary
public import KPZ.Stationary.Uniqueness

@[expose] public section

namespace KPZ.Horizon

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped NNReal ENNReal
noncomputable section

open LPPDifferentiability Reference
open Profiles hiding position
open KPZDirectedLandscape Intrinsic Drift Set

variable {σ : LineLaw} {Q : FieldLaw} {a b : ℝ}

theorem measurable_sublinear (b : ℝ) :
    MeasurableSet {f : Line | Sublinear (f - linearDrift b)} := by
  let S (n m : ℕ) := {f : Line | ∀ x : ℝ, |(f - linearDrift b) x| ≤ m + 1/((n:ℝ)+1)*|x|}
  have hm (n m : ℕ) : IsClosed (S n m) := by
    unfold S
    rw [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const
  have he : {f : Line | Sublinear (f - linearDrift b)} = ⋂ n, ⋃ m, S n m := by
    ext f
    rw [mem_iInter]
    simp only [mem_ofPred_eq,mem_iUnion]
    constructor
    · intro h n
      obtain ⟨C,_,hc⟩ := h (1/((n:ℝ)+1)) (by positivity)
      obtain ⟨m,hm⟩ := exists_nat_ge C
      exact ⟨m,fun x => (hc x).trans (add_le_add_left hm _)⟩
    intro h ε hε
    obtain ⟨n,hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε).exists
    obtain ⟨m,hm⟩ := h n
    exact ⟨m,by positivity,fun x => (hm x).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hn.le (abs_nonneg x)) _)⟩
  rw [he]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => (hm n m).measurableSet

theorem marginal (hn : Normalized σ Q) (hs : Flat.Growth σ)
    (ha : Approximation Q) (hab : a < b) :
    MeasurePreserving (fun p => (pair a b p).2 - linearDrift b)
      (σ.prod σ : Measure (Line × Line)) σ := by
  let V := fun p => (pair a b p).2
  have hm : Measurable V := measurable_snd.comp (measurable_pair a b)
  let ρ : LineLaw := (σ.prod σ).map V
  have hp : MeasurePreserving V (σ.prod σ : Measure (Line × Line)) ρ :=
    ⟨hm,by unfold ρ; rw [ProbabilityMeasure.toMeasure_map]⟩
  have hg : ∀ᵐ f ∂(ρ : Measure Line), Sublinear (f - linearDrift b) := by
    rw [← hp.map_eq]
    apply (ae_map_iff hm.aemeasurable (measurable_sublinear b)).mpr
    rw [ProbabilityMeasure.toMeasure_prod]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_snd.ae hs] with p h₁ h₂
    exact pair_sublinear hab h₁ h₂
  have hi (τ : Time) : MeasurePreserving (Profiles.update τ) (ρ.prod Q : Measure Pair) ρ := by
    have hd := hp.prod (MeasurePreserving.id (Q : Measure Passage))
    have he := ((stationary hn hs ha hab τ).comp measurable_snd).map_eq
    refine ⟨Profiles.measurable_update τ,?_⟩
    rw [ProbabilityMeasure.toMeasure_prod,← hd.map_eq,Measure.map_map (Profiles.measurable_update _) hd.measurable]
    exact he.trans hp.map_eq
  exact (Stationary.unique hn hs hg hi).comp hp

end
end KPZ.Horizon
